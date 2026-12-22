import Target

theorem Necklace.entropy_uniform (r : ℝ) (hr : 0 < r) :
    r * Real.negMulLog (1 / r) = Real.log r := by
  rw [Real.negMulLog_def]
  simp only [one_div, Real.log_inv]
  field_simp

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn _
  classical
  let : NeZero n := ⟨by omega⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hstep : (1 : Fin n) ≠ 0 := by
    intro h
    have v := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at v
  have shift_val (a : Fin n) : (a + 1).val = (a.val + 1) % n := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  let w : ℝ := 1 / (2 * (n : ℝ))
  have hw : 0 < w := by dsimp [w]; positivity
  have htw : w + w = 1 / (n : ℝ) := by dsimp [w]; ring
  have first {a b : Fin n} : b.val = a.val ↔ b = a := Fin.ext_iff.symm
  have second {a b : Fin n} : b.val = (a.val + 1) % n ↔ b = a + 1 := by
    rw [← shift_val a]
    exact Fin.ext_iff.symm
  have no_fixed (a : Fin n) : a ≠ a + 1 := by
    intro eq
    have z : a + 0 = a + 1 := by simpa using eq
    exact hstep (add_left_cancel z).symm
  have split_mass (a b : Fin n) :
      necklaceLaw n (a, b) = (if b = a then w else 0) + (if b = a + 1 then w else 0) := by
    simp only [necklaceLaw, first, second, ← show w = 1 / (2 * (n : ℝ)) from rfl]
    by_cases h : b = a
    · subst b
      simp [no_fixed a]
    · by_cases h' : b = a + 1
      · simp only [ite_eq_left (Or.inr h'), ite_eq_right h, ite_eq_left h', zero_add]
      · have neither : ¬ (b = a ∨ b = a + 1) := fun h'' => h''.elim h h'
        simp only [ite_eq_right neither, ite_eq_right h, ite_eq_right h', add_zero]
  have left_mass (a : Fin n) : ∑ b : Fin n, necklaceLaw n (a, b) = 1 / (n : ℝ) := by
    simp only [split_mass, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact htw
  have right_mass (b : Fin n) : ∑ a : Fin n, necklaceLaw n (a, b) = 1 / (n : ℝ) := by
    have shift (a : Fin n) : b = a + 1 ↔ a = b - 1 := by
      rw [eq_sub_iff_add_eq, eq_comm]
    simp only [split_mass, shift, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact htw
  let support : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun x => 0 < necklaceLaw n x)
  have mass_cases (x : Fin n × Fin n) : necklaceLaw n x = w ∨ necklaceLaw n x = 0 := by
    rcases x with ⟨a, b⟩
    unfold necklaceLaw
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have positive_mass (x : Fin n × Fin n) : 0 < necklaceLaw n x → necklaceLaw n x = w := by
    intro hx
    rcases mass_cases x with hw' | hz
    · exact hw'
    · rw [hz] at hx
      exact (lt_irrefl _ hx).elim
  have vanishes (x : Fin n × Fin n) : ¬ 0 < necklaceLaw n x → necklaceLaw n x = 0 := by
    intro hx
    rcases mass_cases x with hw' | hz
    · rw [hw'] at hx
      exact (hx hw).elim
    · exact hz
  have total : ∑ x : Fin n × Fin n, necklaceLaw n x = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [left_mass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have total_support : (support.card : ℝ) * w = 1 := by
    calc
      _ = ∑ _x ∈ support, w := by simp
      _ = ∑ x ∈ support, necklaceLaw n x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        exact (positive_mass x hx').symm
      _ = ∑ x : Fin n × Fin n, necklaceLaw n x := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : 0 < necklaceLaw n x
        · simp [hx]
        · simp [vanishes x hx]
      _ = 1 := total
  have support_card : support.card = 2 * n := by
    have hcast : (support.card : ℝ) = 2 * (n : ℝ) := by
      dsimp [w] at total_support
      field_simp at total_support
      linarith
    exact_mod_cast hcast
  have fiber_left (a : Fin n) :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 = a), necklaceLaw n x) =
        1 / (n : ℝ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    calc
      _ = ∑ i : Fin n, if i = a then ∑ j : Fin n, necklaceLaw n (i, j) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = a <;> simp [hi]
      _ = _ := by simp [left_mass]
  have fiber_right (b : Fin n) :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.2 = b), necklaceLaw n x) =
        1 / (n : ℝ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type_right]
    calc
      _ = ∑ j : Fin n, if j = b then ∑ i : Fin n, necklaceLaw n (i, j) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = b <;> simp [hj]
      _ = _ := by simp [right_mass]
  have fiber_id (x : Fin n × Fin n) :
      (∑ y ∈ Finset.univ.filter (fun y => y = x), necklaceLaw n y) = necklaceLaw n x := by
    rw [Finset.sum_filter]
    simp
  refine ⟨left_mass, right_mass, support_card, ?_, ?_, ?_⟩
  · simp only [entropyOfMap, fiber_left, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact Necklace.entropy_uniform _ hn'
  · simp only [entropyOfMap, fiber_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact Necklace.entropy_uniform _ hn'
  · calc
      _ = ∑ x ∈ support, Real.negMulLog (necklaceLaw n x) := by
        simp only [entropyOfMap, fiber_id]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : 0 < necklaceLaw n x
        · simp [hx]
        · simp [vanishes x hx]
      _ = ∑ _x ∈ support, Real.negMulLog w := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [positive_mass x (Finset.mem_filter.mp hx).2]
      _ = Real.log (2 * n) := by
        simp only [Finset.sum_const, nsmul_eq_mul, support_card, Nat.cast_mul, Nat.cast_ofNat]
        exact Necklace.entropy_uniform _ (by positivity)
