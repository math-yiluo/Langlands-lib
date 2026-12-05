import Langlands.Algebra.RankOneMatrixParabolic
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! # The matrix-unit basis of the positive root algebra -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.RankOneMatrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι}

local notation "Mat" => Matrix ι ι ℂ

private abbrev E (i j : ι) : Mat := Matrix.single i j 1

/-- Indices outside the two isotropic coordinates. -/
abbrev Middle (a b : ι) := {i : ι // i ≠ a ∧ i ≠ b}

/-- The first family of degree-one matrix units. -/
def upperRoot (i : Middle a b) : positive a b :=
  ⟨Matrix.single a i 1, single_mem_positive (by simp [weight, i.2.1, i.2.2]) _⟩

/-- The second family of degree-one matrix units. -/
def lowerRoot (hab : a ≠ b) (i : Middle a b) : positive a b :=
  ⟨Matrix.single i b 1, single_mem_positive (by simp [weight, hab.symm, i.2.1, i.2.2]) _⟩

theorem lie_upperRoot_upperRoot (i j : Middle a b) : ⁅upperRoot i, upperRoot j⁆ = 0 := by
  apply Subtype.ext
  change E a i * E a j - E a j * E a i = 0
  simp [E, i.2.1, j.2.1]

theorem lie_lowerRoot_lowerRoot (hab : a ≠ b) (i j : Middle a b) :
    ⁅lowerRoot hab i, lowerRoot hab j⁆ = 0 := by
  apply Subtype.ext
  change E (i : ι) b * E (j : ι) b - E (j : ι) b * E (i : ι) b = 0
  simp [E, i.2.2.symm, j.2.2.symm]

theorem lie_upperRoot_lowerRoot (hab : a ≠ b) (i j : Middle a b) :
    ⁅upperRoot i, lowerRoot hab j⁆ = if i = j then centralRoot hab else 0 := by
  apply Subtype.ext
  by_cases hij : i = j
  · subst j
    change E a i * E (i : ι) b - E (i : ι) b * E a i = _
    simp [E, hab.symm, centralRoot]
  · have hij' : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
    change E a i * E (j : ι) b - E (j : ι) b * E a i = _
    simp [E, hij, hij', hab.symm]

omit [Fintype ι] in
private theorem position_cases (hab : a ≠ b) {i j : ι} (h : weight a b j < weight a b i) :
    (i = a ∧ j = b) ∨ (i = a ∧ j ∈ ({x | x ≠ a ∧ x ≠ b} : Set ι)) ∨
      (j = b ∧ i ∈ ({x | x ≠ a ∧ x ≠ b} : Set ι)) := by
  have hi : i ≠ b := by
    intro hi
    rw [hi, weight_right hab] at h
    exact (not_lt_of_ge (neg_one_le_weight a b j)) h
  have hj : j ≠ a := by
    intro hj
    rw [hj, weight_left] at h
    exact (not_lt_of_ge (weight_le_one a b i)) h
  by_cases ha : i = a
  · by_cases hb : j = b
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (Or.inl ⟨ha, hj, hb⟩)
  · by_cases hb : j = b
    · exact Or.inr (Or.inr ⟨hb, ha, hi⟩)
    · exfalso
      simp [weight, ha, hb, hi, hj] at h

private abbrev Support (a b : ι) :=
  {p : ι × ι // weight a b p.2 < weight a b p.1}

private def rootPosition (hab : a ≠ b) : Option (Middle a b ⊕ Middle a b) → Support a b
  | none => ⟨(a, b), by simp [hab]⟩
  | some (Sum.inl i) => ⟨(a, i), by simp [weight, i.2.1, i.2.2]⟩
  | some (Sum.inr i) => ⟨(i, b), by simp [weight, hab.symm, i.2.1, i.2.2]⟩

omit [Fintype ι] in
private theorem rootPosition_bijective (hab : a ≠ b) : Function.Bijective (rootPosition hab) := by
  constructor
  · intro p q hpq
    have h := congrArg Subtype.val hpq
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some q =>
        cases q with
        | inl j => exact (j.2.2 (congrArg Prod.snd h).symm).elim
        | inr j => exact (j.2.1 (congrArg Prod.fst h).symm).elim
    | some p =>
      cases q with
      | none =>
        cases p with
        | inl i => exact (i.2.2 (congrArg Prod.snd h)).elim
        | inr i => exact (i.2.1 (congrArg Prod.fst h)).elim
      | some q =>
        cases p with
        | inl i =>
          cases q with
          | inl j =>
            have hij : i = j := Subtype.ext (congrArg Prod.snd h)
            rw [hij]
          | inr j => exact (i.2.2 (congrArg Prod.snd h)).elim
        | inr i =>
          cases q with
          | inl j => exact (i.2.1 (congrArg Prod.fst h)).elim
          | inr j =>
            have hij : i = j := Subtype.ext (congrArg Prod.fst h)
            rw [hij]
  · rintro ⟨⟨i, j⟩, h⟩
    obtain (⟨rfl, rfl⟩ | ⟨rfl, hj⟩ | ⟨rfl, hi⟩) := position_cases hab h
    · exact ⟨none, rfl⟩
    · exact ⟨some (Sum.inl ⟨j, hj⟩), rfl⟩
    · exact ⟨some (Sum.inr ⟨i, hi⟩), rfl⟩

private def supportCoordinates (a b : ι) : positive a b ≃ₗ[ℂ] (Support a b → ℂ) where
  toFun X p := (X : Mat) p.1.1 p.1.2
  invFun v := ⟨fun i j => if h : weight a b j < weight a b i then v ⟨(i, j), h⟩ else 0,
    fun i j h => dite_eq_right (not_lt_of_ge h)⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    change (if h : weight a b j < weight a b i then (X : Mat) i j else 0) = (X : Mat) i j
    by_cases h : weight a b j < weight a b i
    · simp [h]
    · simp [h, mem_positive.mp X.2 i j (le_of_not_gt h)]
  right_inv v := by
    funext p
    exact dite_eq_left p.2
  map_add' X Y := rfl
  map_smul' c X := rfl

private def supportBasis (a b : ι) : Module.Basis (Support a b) ℂ (positive a b) :=
  (Pi.basisFun ℂ (Support a b)).map (supportCoordinates a b).symm

private theorem supportBasis_apply (p : Support a b) :
    (supportBasis a b p : Mat) = Matrix.single p.1.1 p.1.2 1 := by
  ext i j
  change ((supportCoordinates a b).symm (Pi.basisFun ℂ (Support a b) p) : Mat) i j = _
  rw [Pi.basisFun_apply]
  by_cases h : weight a b j < weight a b i
  · change (if h' : weight a b j < weight a b i then
        (Pi.single p 1 : Support a b → ℂ) ⟨(i, j), h'⟩ else (0 : ℂ)) = _
    rw [dite_eq_left h]
    by_cases hEq : p.1 = (i, j)
    · have hp : p = ⟨(i, j), h⟩ := Subtype.ext hEq
      subst p
      simp
    · have hne : ¬ (p.1.1 = i ∧ p.1.2 = j) := by
        simpa [Prod.ext_iff] using hEq
      have hne' : (⟨(i, j), h⟩ : Support a b) ≠ p := fun hp =>
        hEq (congrArg Subtype.val hp.symm)
      simp [Pi.single_eq_of_ne hne', hne]
  · change (if h' : weight a b j < weight a b i then
        (Pi.single p 1 : Support a b → ℂ) ⟨(i, j), h'⟩ else (0 : ℂ)) = _
    rw [dite_eq_right h]
    have hne : ¬ (p.1.1 = i ∧ p.1.2 = j) := by
      rintro ⟨hi, hj⟩
      exact h (by simpa [hi, hj] using p.2)
    simp [hne]

/-- The matrix-unit basis ordered by the central unit and the two degree-one families. -/
def positiveRootBasis (hab : a ≠ b) :
    Module.Basis (Option (Middle a b ⊕ Middle a b)) ℂ (positive a b) :=
  (supportBasis a b).reindex (Equiv.ofBijective (rootPosition hab) (rootPosition_bijective hab)).symm

@[simp] theorem positiveRootBasis_none (hab : a ≠ b) :
    positiveRootBasis hab none = centralRoot hab := by
  apply Subtype.ext
  rw [positiveRootBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
  exact supportBasis_apply (rootPosition hab none)

@[simp] theorem positiveRootBasis_inl (hab : a ≠ b) (i : Middle a b) :
    positiveRootBasis hab (some (Sum.inl i)) = upperRoot i := by
  apply Subtype.ext
  rw [positiveRootBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
  exact supportBasis_apply (rootPosition hab (some (Sum.inl i)))

@[simp] theorem positiveRootBasis_inr (hab : a ≠ b) (i : Middle a b) :
    positiveRootBasis hab (some (Sum.inr i)) = lowerRoot hab i := by
  apply Subtype.ext
  rw [positiveRootBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
  exact supportBasis_apply (rootPosition hab (some (Sum.inr i)))

private theorem lie_diagonal_single (f : ι → ℂ) (i j : ι) :
    ⁅Matrix.diagonal f, Matrix.single i j (1 : ℂ)⁆ =
      (f i - f j) • Matrix.single i j 1 := by
  ext u v
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hu : i = u <;> by_cases hv : j = v <;>
    simp [Matrix.smul_apply, hu, hv]

theorem lie_diagonal_centralRoot (hab : a ≠ b) (f : ι → ℂ) :
    ⁅Matrix.diagonal f, (centralRoot hab : Mat)⁆ = (f a - f b) • (centralRoot hab : Mat) :=
  lie_diagonal_single f a b

theorem lie_diagonal_upperRoot (f : ι → ℂ) (i : Middle a b) :
    ⁅Matrix.diagonal f, (upperRoot i : Mat)⁆ = (f a - f i) • (upperRoot i : Mat) :=
  lie_diagonal_single f a i

theorem lie_diagonal_lowerRoot (hab : a ≠ b) (f : ι → ℂ) (i : Middle a b) :
    ⁅Matrix.diagonal f, (lowerRoot hab i : Mat)⁆ = (f i - f b) • (lowerRoot hab i : Mat) :=
  lie_diagonal_single f i b

end Langlands.Algebra.RankOneMatrix
