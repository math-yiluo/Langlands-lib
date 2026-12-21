import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagLevi

/-! # Scalar split directions for the classical families -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks EvenOrthogonal.MatrixModel
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- Exactly two axes have label zero. -/
def IsResidualPlane (lab : Fin n → ℤ) : Prop :=
  ∃ i j, i ≠ j ∧ lab i = 0 ∧ lab j = 0 ∧ ∀ k, lab k = 0 → k = i ∨ k = j

private theorem rev_unique {i j : Fin n} (hi : i.rev = i) (hj : j.rev = j) : i = j := by
  have hi' := congrArg Fin.val hi
  have hj' := congrArg Fin.val hj
  rw [Fin.val_rev] at hi' hj'
  exact Fin.ext (by omega)

private theorem planeTest_fixed {K : Type*} [RCLike K]
    [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) G}
    (F : FormLie R) {lab : Fin n → ℤ} (hl : ∀ i, lab (F.p i) = -lab i)
    (k : Fin n) (hk : F.p k = k) : F.PlaneTest lab := by
  intro i j hij hp _ h
  have hz := hl k
  rw [hk] at hz
  rcases h k (by omega) with rfl | rfl
  · exact (hij (F.p.injective (hk.trans hp.symm))).elim
  · exact (hij (hp.symm.trans hk)).elim

section BC

open SplitBC
variable (K : Type*) [RCLike K]

private theorem alternating_coeff (i : Index .sp n) :
    (gramSign .sp n K i.rev : K) = -(gramSign .sp n K i : K) := by
  have hi := i.isLt
  simp only [size] at hi
  by_cases h : n ≤ i.val <;> simp [gramSign, h] <;> simp only [size] <;> omega

variable (b : Family) (m : ℕ) [IsModuleTopology ℝ (Mat b m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat b m K)).IsPositive)

theorem bc_signs : (bcLie b m K hp).Signs := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun i j => ?_⟩
  change (gramSign b m K i.rev.rev : K) * gramSign b m K j.rev =
    (gramSign b m K j.rev.rev : K) * gramSign b m K i.rev
  rw [Fin.rev_rev, Fin.rev_rev]
  cases b
  · rw [alternating_coeff K j, alternating_coeff K i, mul_neg, mul_neg, mul_comm]
  · simp [gramSign]

theorem bc_scalar (lab : Index b m → ℤ) (hl : IsSelfDual lab) :
    (bcFlag b m K hp lab hl).HasScalarSplit := by
  apply (bcLie b m K hp).scalar _ _ (bc_signs K b m hp) hl
  · cases b
    · intro i j _ hpj _ _
      change j.rev = i at hpj
      subst i
      refine ⟨1, ?_⟩
      change (1 : K) * gramSign .sp m K j.rev ≠ 1 * (gramSign .sp m K j.rev.rev : K)
      rw [Fin.rev_rev, one_mul, one_mul, alternating_coeff]
      intro h
      exact (gramSign .sp m K j).ne_zero (neg_eq_self.mp h)
    · let k : Index .oddSO m := ⟨m, by simp only [size]; omega⟩
      apply planeTest_fixed (bcLie .oddSO m K hp) (lab := lab) hl k
      change k.rev = k
      apply Fin.ext
      rw [Fin.val_rev]
      simp only [k, size]
      omega
  · exact fun _ _ h hi hj => (h (rev_unique hi hj)).elim

end BC

private theorem parity_rev (i : Fin n) :
    (-1 : ℂ) ^ i.val = (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ i.rev.val := by
  have he : n - 1 = i.val + i.rev.val := by rw [Fin.val_rev]; omega
  rw [he, pow_add, mul_assoc, ← mul_pow]
  simp

theorem unitary_signs : (unitaryLie n).Signs := by
  refine ⟨fun a => star_star a, fun i => ?_, fun i j => ?_⟩
  · change star (((-1 : ℂˣ) ^ i.rev.val : ℂˣ) : ℂ) = _
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, star_pow, star_neg, star_one]
    rfl
  · change (((-1 : ℂˣ) ^ i.rev.rev.val : ℂˣ) : ℂ) * ((-1 : ℂˣ) ^ j.rev.val : ℂˣ) =
      (((-1 : ℂˣ) ^ j.rev.rev.val : ℂˣ) : ℂ) * ((-1 : ℂˣ) ^ i.rev.val : ℂˣ)
    simp only [Fin.rev_rev, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [parity_rev i, parity_rev j, mul_assoc, mul_assoc, mul_comm ((-1 : ℂ) ^ i.rev.val)]

theorem unitary_scalar (lab : Fin n → ℤ) (hl : IsSelfDual lab) :
    (unitaryFlag lab hl).HasScalarSplit := by
  apply (unitaryLie n).scalar _ _ unitary_signs hl
  · intro i j _ _ _ _
    let F := unitaryLie n
    by_cases he : F.c j = F.c i
    · refine ⟨Complex.I, ?_⟩
      change Complex.I * (F.c j : ℂ) ≠ star Complex.I * (F.c i : ℂ)
      rw [he, Complex.star_def, Complex.conj_I]
      intro h
      exact Complex.I_ne_zero (neg_eq_self.mp (mul_right_cancel₀ (F.c i).ne_zero h.symm))
    · refine ⟨1, ?_⟩
      rw [map_one, one_mul, one_mul]
      exact fun h => he (Units.ext h)
  · exact fun _ _ h hi hj => (h (rev_unique hi hj)).elim

section Even

variable {m : ℕ} {K : Type*} [RCLike K] [IsModuleTopology ℝ (evenMat m K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (evenMat m K) G} {split : Bool}

private theorem even_scalar (F : FormLie R) (hp : F.p = evenPerm m split)
    (hc : F.c = 1) (hσ : F.σ = AlgEquiv.refl) (hr : split = false → ∀ a : K, star a = a)
    {lab : Coord m → ℤ} (hl : ∀ i, lab (evenPerm m split i) = -lab i)
    (hn : split = true → ¬IsResidualPlane lab) (P : FlagPair R lab) : P.HasScalarSplit := by
  have hlf : ∀ i, lab (F.p i) = -lab i := hp.symm ▸ hl
  refine F.scalar P ?_ ?_ hlf ?_
  · intro i j h hi hj a
    cases split
    · simp [hσ, hc, hr rfl]
    · rw [hp] at hi hj
      exact (h (rev_unique hi hj)).elim
  · rw [FormLie.Signs, hσ, hc]
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · cases split
    · exact planeTest_fixed F hlf (mid m) (by rw [hp]; exact pairPerm_mid m)
    · intro i j he hj hi hh
      have e := hlf j
      rw [hj, hi] at e
      exact (hn rfl ⟨i, j, he, hi, by omega, hh⟩).elim

variable (k : ℕ) (s : Bool) (L : Type*) [RCLike L] [IsModuleTopology ℝ (evenMat k L)]
  (hpos : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat k L)).IsPositive)
  (hreal : s = false → ∀ a : L, star a = a)
  (lab : Coord k → ℤ) (hl : ∀ i, lab (evenPerm k s i) = -lab i)
  (hn : s = true → ¬IsResidualPlane lab)

include hreal hn in
theorem orthogonal_scalar : (orthogonalFlag k s L hpos lab hl).HasScalarSplit :=
  even_scalar (orthogonalLie k s L hpos) rfl rfl rfl hreal hl hn _

include hreal hn in
theorem special_scalar : (specialFlag k s L hpos lab hl).HasScalarSplit :=
  even_scalar (specialLie k s L hpos) rfl rfl rfl hreal hl hn _

end Even

theorem glReal_scalar (lab : Fin n → ℤ) : (glRealFlag lab).HasScalarSplit :=
  FlagPair.scalar_linear _ rfl

theorem glComplex_scalar (lab : Fin n → ℤ) : (glComplexFlag lab).HasScalarSplit :=
  FlagPair.scalar_linear _ rfl

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
