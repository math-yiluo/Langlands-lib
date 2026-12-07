import Langlands.Representation.RealReductive.Bridge.HarrisDiscreteSeriesLowestKTypeStatement
import Langlands.Shimura.Unitary.HarrisUnitaryCompactLieInvariance
import Langlands.Shimura.Unitary.HarrisCentralPairCompatibility
import Langlands.Representation.Archimedean.HighestWeightCyclicIntertwiner
import Langlands.Representation.Archimedean.Kostant.ProductGradingHighestWeight
import Langlands.Shimura.Unitary.HarrisUnitaryDiagonalCircle
import Langlands.Representation.CyclicSpan
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors
import Mathlib.Data.Fin.Tuple.Sort

/-! # Highest weight vectors for the compact Lie algebra of the Harris unitary pair -/

noncomputable section

open Module
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [DecidableEq I]

local notation "𝔲" => HarrisUnitaryLieAlgebra n I

/-! ## Matrix units -/

/-- The matrix unit `E_ab` at the factor `i` of `∏_{i ∈ I} 𝔤𝔩_n(ℂ)`. -/
def harrisUnitaryUnit (i : I) (a b : Fin n) : HarrisUnitaryLieAlgebra n I :=
  Langlands.RealReductive.Bridge.harrisRootVector i a b

/-- The entry `(j, p, q)` as a linear functional. -/
def harrisUnitaryEntry (j : I) (p q : Fin n) : HarrisUnitaryLieAlgebra n I →ₗ[ℂ] ℂ where
  toFun X := X.matrices j p q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq I] in
@[simp] theorem harrisUnitaryEntry_apply (j : I) (p q : Fin n) (X : 𝔲) :
    harrisUnitaryEntry j p q X = X.matrices j p q := rfl

theorem matrices_harrisUnitaryUnit (i : I) (a b : Fin n) (j : I) (p q : Fin n) :
    (harrisUnitaryUnit i a b : 𝔲).matrices j p q = if j = i ∧ a = p ∧ b = q then 1 else 0 := by
  by_cases hj : j = i
  · subst hj
    simp [harrisUnitaryUnit, Langlands.RealReductive.Bridge.harrisRootVector, Matrix.single_apply]
  · simp [harrisUnitaryUnit, Langlands.RealReductive.Bridge.harrisRootVector, hj]

omit [DecidableEq I] in
theorem harrisUnitary_ext_entry {X Y : 𝔲}
    (h : ∀ j p q, harrisUnitaryEntry j p q X = harrisUnitaryEntry j p q Y) : X = Y := by
  apply HarrisUnitaryLieAlgebra.ext
  funext j
  ext p q
  exact h j p q

/-- Every element is the combination of the matrix units with its entries. -/
theorem eq_sum_harrisUnitaryUnit [Fintype I] (X : 𝔲) :
    X = ∑ i, ∑ a, ∑ b, X.matrices i a b • (harrisUnitaryUnit i a b : 𝔲) := by
  refine harrisUnitary_ext_entry fun j p q => ?_
  simp only [map_sum, map_smul, harrisUnitaryEntry_apply, matrices_harrisUnitaryUnit, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
  rw [Finset.sum_eq_single p (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single q (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- A diagonal element is the combination of the diagonal matrix units. -/
theorem eq_sum_harrisUnitaryUnit_of_diagonal [Fintype I] {X : 𝔲}
    (hX : ∀ i a b, a ≠ b → X.matrices i a b = 0) :
    X = ∑ i, ∑ a, X.matrices i a a • (harrisUnitaryUnit i a a : 𝔲) := by
  conv_lhs => rw [eq_sum_harrisUnitaryUnit X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [hX i a b (Ne.symm hb), zero_smul])
    (by simp)]

/-! ## The compact Lie algebra -/

variable (d : I)

local notation "𝔨" => harrisUnitaryCompactLie n I d

/-- The signature block of an index at the distinguished factor. -/
def harrisUnitaryBlock (a : Fin n) : Prop := a.val < n - 1

omit [DecidableEq I] in
/-- Membership in the compact Lie algebra: the entries of the distinguished factor that join the
two signature blocks vanish. -/
theorem mem_harrisUnitaryCompactLie_iff_entries {X : 𝔲} :
    X ∈ 𝔨 ↔ ∀ a b : Fin n, ¬ (harrisUnitaryBlock a ↔ harrisUnitaryBlock b) →
      X.matrices d a b = 0 := by
  change X.matrices d * signatureMatrix n (n - 1) = signatureMatrix n (n - 1) * X.matrices d ↔ _
  constructor
  · intro h a b hab
    have he := congrFun (congrFun h a) b
    simp only [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    unfold harrisUnitaryBlock at hab
    by_cases ha : a.val < n - 1 <;> by_cases hb : b.val < n - 1 <;> simp only [ha, hb] at hab he
    all_goals first
      | exact absurd trivial hab
      | (simp only [ite_true, ite_false] at he; linear_combination (1 / 2 : ℂ) * he)
      | (simp only [ite_true, ite_false] at he; linear_combination (-1 / 2 : ℂ) * he)
  · intro h
    ext a b
    simp only [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hab : harrisUnitaryBlock a ↔ harrisUnitaryBlock b
    · unfold harrisUnitaryBlock at hab
      by_cases ha : a.val < n - 1
      · simp [ha, hab.mp ha]
      · have hb : ¬ b.val < n - 1 := fun hb => ha (hab.mpr hb)
        simp [ha, hb]
    · rw [h a b hab]
      simp

/-- A matrix unit lies in the compact Lie algebra exactly when it is away from the
distinguished factor or joins two indices of one signature block. -/
theorem harrisUnitaryUnit_mem_compactLie_iff (i : I) (a b : Fin n) :
    (harrisUnitaryUnit i a b : 𝔲) ∈ 𝔨 ↔
      (i = d → (harrisUnitaryBlock a ↔ harrisUnitaryBlock b)) := by
  rw [mem_harrisUnitaryCompactLie_iff_entries]
  constructor
  · intro h hi
    by_contra hab
    have := h a b hab
    rw [matrices_harrisUnitaryUnit] at this
    simp [hi] at this
  · intro h p q hpq
    rw [matrices_harrisUnitaryUnit]
    split_ifs with he
    · obtain ⟨rfl, rfl, rfl⟩ := he
      exact absurd (h rfl) hpq
    · rfl

/-- The matrix units with a nonzero entry of an element of the compact Lie algebra lie in the
compact Lie algebra. -/
theorem harrisUnitaryUnit_mem_compactLie_of_entry_ne_zero {X : 𝔲} (hX : X ∈ 𝔨) {i : I}
    {a b : Fin n} (h : X.matrices i a b ≠ 0) : (harrisUnitaryUnit i a b : 𝔲) ∈ 𝔨 := by
  rw [harrisUnitaryUnit_mem_compactLie_iff]
  rintro rfl
  by_contra hab
  exact h ((mem_harrisUnitaryCompactLie_iff_entries i).mp hX a b hab)

omit [DecidableEq I] in
/-- Diagonal elements lie in the compact Lie algebra. -/
theorem mem_harrisUnitaryCompactLie_of_diagonal {X : 𝔲}
    (hX : ∀ i a b, a ≠ b → X.matrices i a b = 0) : X ∈ 𝔨 := by
  rw [mem_harrisUnitaryCompactLie_iff_entries]
  intro a b hab
  apply hX
  rintro rfl
  exact hab Iff.rfl

/-! ## The diagonal grading -/

/-- The diagonal element with entries `c i a` at the factor `i`. -/
def harrisUnitaryGrading (c : I → Fin n → ℤ) : HarrisUnitaryLieAlgebra n I :=
  HarrisUnitaryLieAlgebra.mk (Kostant.productDiagonalGrading (n := fun _ => n) fun i j => (c i j : ℝ))

omit [DecidableEq I] in
theorem matrices_harrisUnitaryGrading (c : I → Fin n → ℤ) (i : I) (a b : Fin n) :
    (harrisUnitaryGrading c : 𝔲).matrices i a b = if a = b then (c i a : ℂ) else 0 := by
  simp only [harrisUnitaryGrading, HarrisUnitaryLieAlgebra.matrices_mk,
    Kostant.productDiagonalGrading, Matrix.diagonal_apply, Complex.ofReal_intCast]

omit [DecidableEq I] in
theorem harrisUnitaryGrading_diagonal (c : I → Fin n → ℤ) :
    ∀ i a b, a ≠ b → (harrisUnitaryGrading c : 𝔲).matrices i a b = 0 := by
  intro i a b hab
  rw [matrices_harrisUnitaryGrading, ite_eq_right hab]

/-- The matrix unit `E_ab` at `i` is an eigenvector of the adjoint action of the grading with
eigenvalue `c i a - c i b`. -/
theorem lie_harrisUnitaryGrading_unit (c : I → Fin n → ℤ) (i : I) (a b : Fin n) :
    ⁅harrisUnitaryGrading c, (harrisUnitaryUnit i a b : 𝔲)⁆ =
      ((c i a - c i b : ℤ) : ℂ) • (harrisUnitaryUnit i a b : 𝔲) := by
  refine harrisUnitary_ext_entry fun j p q => ?_
  simp only [harrisUnitaryEntry_apply, HarrisUnitaryLieAlgebra.matrices_lie,
    HarrisUnitaryLieAlgebra.matrices_smul, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hH : (harrisUnitaryGrading c : 𝔲).matrices j =
      Matrix.diagonal fun t => (c j t : ℂ) := by
    ext p' q'
    rw [matrices_harrisUnitaryGrading, Matrix.diagonal_apply]
  rw [hH, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change (c j p : ℂ) * (harrisUnitaryUnit i a b : 𝔲).matrices j p q -
      (harrisUnitaryUnit i a b : 𝔲).matrices j p q * (c j q : ℂ) = _ * (harrisUnitaryUnit i a b : 𝔲).matrices j p q
  rw [matrices_harrisUnitaryUnit]
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    push_cast
    ring
  · simp

theorem matrices_harrisUnitaryUnit_diag (i : I) (a : Fin n) (k : I) :
    (harrisUnitaryUnit i a a : 𝔲).matrices k =
      Matrix.diagonal fun t => if k = i ∧ t = a then (1 : ℂ) else 0 := by
  ext p q
  rw [matrices_harrisUnitaryUnit, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [ite_eq_left rfl]
    by_cases h : k = i ∧ p = a
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨h1, h2, -⟩
      exact h ⟨h1, h2.symm⟩
  · rw [ite_eq_right hpq, ite_eq_right]
    rintro ⟨-, rfl, rfl⟩
    exact hpq rfl

theorem lie_harrisUnitaryUnit_diag (i j : I) (a b : Fin n) :
    ⁅(harrisUnitaryUnit i a a : 𝔲), (harrisUnitaryUnit j b b : 𝔲)⁆ = 0 := by
  apply HarrisUnitaryLieAlgebra.ext
  funext k
  change (harrisUnitaryUnit i a a : 𝔲).matrices k * (harrisUnitaryUnit j b b : 𝔲).matrices k -
      (harrisUnitaryUnit j b b : 𝔲).matrices k * (harrisUnitaryUnit i a a : 𝔲).matrices k =
    (0 : 𝔲).matrices k
  rw [matrices_harrisUnitaryUnit_diag, matrices_harrisUnitaryUnit_diag,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have h : (fun t : Fin n => (if k = i ∧ t = a then (1 : ℂ) else 0) *
      (if k = j ∧ t = b then (1 : ℂ) else 0)) =
      fun t => (if k = j ∧ t = b then (1 : ℂ) else 0) * (if k = i ∧ t = a then (1 : ℂ) else 0) :=
    funext fun t => mul_comm _ _
  rw [h, sub_self]
  rfl

/-! ## Cyclic submodules and a basis of the compact Lie algebra -/

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The submodule generated by a vector under a Lie algebra lies in every stable submodule
containing it. -/
theorem cyclicLieSubmodule_le_of_stable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) {x : V} {R : Submodule ℂ V} (hx : x ∈ R)
    (hR : ∀ X, ∀ v ∈ R, ρ X v ∈ R) : cyclicLieSubmodule ρ x ≤ R := by
  have key : ∀ t : TensorAlgebra ℂ L, ∀ v ∈ R,
      UniversalEnvelopingAlgebra.lift ℂ ρ (UniversalEnvelopingAlgebra.mkAlgHom ℂ L t) v ∈ R := by
    intro t
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      intro v hv
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        Module.End.one_apply]
      exact R.smul_mem r hv
    | ι X =>
      intro v hv
      have h : UniversalEnvelopingAlgebra.mkAlgHom ℂ L (TensorAlgebra.ι ℂ X) =
          UniversalEnvelopingAlgebra.ι ℂ X := rfl
      rw [h, UniversalEnvelopingAlgebra.lift_ι_apply]
      exact hR X v hv
    | mul a b ha hb =>
      intro v hv
      rw [map_mul, map_mul, Module.End.mul_apply]
      exact ha _ (hb v hv)
    | add a b ha hb =>
      intro v hv
      rw [map_add, map_add, LinearMap.add_apply]
      exact R.add_mem (ha v hv) (hb v hv)
  rintro u ⟨z, rfl⟩
  obtain ⟨t, rfl⟩ := RingCon.mkₐ_surjective (α := ℂ) (UniversalEnvelopingAlgebra.ringCon ℂ L) z
  exact key t x hx

omit [DecidableEq I] in
theorem linearIndependent_harrisUnitaryUnit [DecidableEq I] :
    LinearIndependent ℂ (fun p : I × Fin n × Fin n => (harrisUnitaryUnit p.1 p.2.1 p.2.2 : 𝔲)) := by
  rw [linearIndependent_iff']
  intro s g hg p hp
  have h := congrArg (harrisUnitaryEntry p.1 p.2.1 p.2.2) hg
  simp only [map_sum, map_smul, harrisUnitaryEntry_apply, matrices_harrisUnitaryUnit, smul_eq_mul,
    map_zero, mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_eq_single p] at h
  · simpa using h
  · intro q _ hq
    rw [ite_eq_right_iff]
    intro hpq
    exact absurd (Prod.ext hpq.1.symm (Prod.ext hpq.2.1 hpq.2.2)) hq
  · intro h'
    exact absurd hp h'

variable [Fintype I]

/-- The matrix units lying in the compact Lie algebra. -/
abbrev HarrisCompactCoord := {p : I × Fin n × Fin n // (harrisUnitaryUnit p.1 p.2.1 p.2.2 : 𝔲) ∈ 𝔨}

noncomputable instance harrisCompactCoordFintype : Fintype (HarrisCompactCoord (n := n) d) :=
  Fintype.ofFinite _

/-- A compact matrix unit as an element of the compact Lie algebra. -/
def harrisCompactUnit (q : HarrisCompactCoord (n := n) d) : 𝔨 :=
  ⟨harrisUnitaryUnit q.1.1 q.1.2.1 q.1.2.2, q.2⟩

/-- Every element of the compact Lie algebra is the combination of the compact matrix units with
its entries. -/
theorem eq_sum_harrisCompactUnit (X : 𝔨) :
    X = ∑ q : HarrisCompactCoord (n := n) d,
      (X : 𝔲).matrices q.1.1 q.1.2.1 q.1.2.2 • harrisCompactUnit d q := by
  classical
  have hX : (X : 𝔲) = ∑ q : HarrisCompactCoord (n := n) d,
      (X : 𝔲).matrices q.1.1 q.1.2.1 q.1.2.2 • harrisUnitaryUnit q.1.1 q.1.2.1 q.1.2.2 := by
    refine harrisUnitary_ext_entry fun j p q => ?_
    simp only [map_sum, map_smul, harrisUnitaryEntry_apply, matrices_harrisUnitaryUnit,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hmem : (harrisUnitaryUnit j p q : 𝔲) ∈ 𝔨
    · rw [Finset.sum_eq_single (⟨(j, p, q), hmem⟩ : HarrisCompactCoord (n := n) d)]
      · simp
      · rintro r - hr
        rw [ite_eq_right_iff]
        rintro ⟨h1, h2, h3⟩
        exact absurd (Subtype.ext (Prod.ext h1.symm (Prod.ext h2 h3))) hr
      · simp
    · rw [Finset.sum_eq_zero]
      · by_contra h0
        exact hmem (harrisUnitaryUnit_mem_compactLie_of_entry_ne_zero d X.2 h0)
      · rintro ⟨⟨i', a', b'⟩, hr⟩ -
        rw [ite_eq_right_iff]
        rintro ⟨h1, h2, h3⟩
        subst h1 h2 h3
        exact absurd hr hmem
  apply Subtype.ext
  conv_lhs => rw [hX]
  rw [AddSubmonoidClass.coe_finsetSum]
  rfl

/-- The basis of the compact Lie algebra formed by its matrix units. -/
def harrisCompactBasis : Basis (HarrisCompactCoord (n := n) d) ℂ 𝔨 := by
  classical
  refine Basis.mk (v := harrisCompactUnit d) ?_ ?_
  · apply LinearIndependent.of_comp ((𝔨).incl : 𝔨 →ₗ[ℂ] 𝔲)
    exact (linearIndependent_harrisUnitaryUnit (n := n) (I := I)).comp Subtype.val
      Subtype.val_injective
  · rintro X -
    rw [eq_sum_harrisCompactUnit d X]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

theorem harrisCompactBasis_apply (q : HarrisCompactCoord (n := n) d) :
    harrisCompactBasis d q = harrisCompactUnit d q := by
  simp [harrisCompactBasis]

omit [Fintype I] in
theorem harrisUnitaryUnit_diag_mem_compactLie (i : I) (a : Fin n) :
    (harrisUnitaryUnit i a a : 𝔲) ∈ 𝔨 := by
  apply mem_harrisUnitaryCompactLie_of_diagonal
  intro j p q hpq
  rw [matrices_harrisUnitaryUnit, ite_eq_right]
  rintro ⟨-, rfl, rfl⟩
  exact hpq rfl

/-- A diagonal element of the compact Lie algebra is the combination of the diagonal matrix
units. -/
theorem eq_sum_harrisCompactDiag {X : 𝔨} (hX : ∀ i a b, a ≠ b → (X : 𝔲).matrices i a b = 0) :
    X = ∑ i, ∑ a, (X : 𝔲).matrices i a a •
      (⟨harrisUnitaryUnit i a a, harrisUnitaryUnit_diag_mem_compactLie d i a⟩ : 𝔨) := by
  apply Subtype.ext
  conv_lhs => rw [eq_sum_harrisUnitaryUnit_of_diagonal hX]
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  rfl

omit [Fintype I] in
/-- The grading as an element of the compact Lie algebra. -/
def harrisCompactGrading (c : I → Fin n → ℤ) : 𝔨 :=
  ⟨harrisUnitaryGrading c, mem_harrisUnitaryCompactLie_of_diagonal d (harrisUnitaryGrading_diagonal c)⟩

omit [Fintype I] in
theorem lie_harrisCompactGrading_unit (c : I → Fin n → ℤ) (q : HarrisCompactCoord (n := n) d) :
    ⁅harrisCompactGrading d c, harrisCompactUnit d q⁆ =
      ((c q.1.1 q.1.2.1 - c q.1.1 q.1.2.2 : ℤ) : ℂ) • harrisCompactUnit d q := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  exact lie_harrisUnitaryGrading_unit c _ _ _

/-! ## Highest weight vectors for the compact Lie algebra -/

/-- `x` is a highest weight vector of weight `μ` for the compact Lie algebra and the positive
compact roots of the grading `c`: every element of the compact Lie algebra supported on the
entries `(i, a, b)` with `c i b < c i a` kills `x`, and every diagonal element `X` acts on `x`
by `∑ i, ∑ a, μ i a * X i a a`. -/
def IsHarrisCompactHighest (ρ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V) (c : I → Fin n → ℤ)
    (μ : I → Fin n → ℂ) (x : V) : Prop :=
  (∀ X : 𝔨, (∀ (i : I) (a b : Fin n), c i a ≤ c i b → (X : 𝔲).matrices i a b = 0) →
    ρ X x = 0) ∧
  ∀ X : 𝔨, (∀ (i : I) (a b : Fin n), a ≠ b → (X : 𝔲).matrices i a b = 0) →
    ρ X x = (∑ i, ∑ a, μ i a * (X : 𝔲).matrices i a a) • x

omit [Fintype I] [DecidableEq I] in
/-- A linear map on the compact Lie algebra extends linearly to `∏ 𝔤𝔩_n(ℂ)`. -/
theorem exists_harrisCompactExtension {N : Type*} [AddCommGroup N] [Module ℂ N]
    (f : 𝔨 →ₗ[ℂ] N) : ∃ g : 𝔲 →ₗ[ℂ] N, ∀ X : 𝔨, g X = f X := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (p := (𝔨).toSubmodule) f
  exact ⟨g, fun X => LinearMap.congr_fun hg X⟩

/-- An action of the compact Lie algebra differentiating an action of the compact group along
tangent curves extends to a linear map on `∏ 𝔤𝔩_n(ℂ)` with the same derivative clause. -/
theorem exists_harrisCompactLinearExtension (hn : 0 < n)
    (κ : Representation ℂ (harrisUnitaryCompact n I d) V) (ρ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hκ : ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : 𝔲) (hX : X ∈ 𝔨),
      (harrisUnitaryStabilizerPair n I d).IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (κ (γ t) v)) (ℓ (ρ ⟨X, hX⟩ v)) 0) :
    ∃ π : 𝔲 →ₗ[ℂ] Module.End ℂ V, (∀ X : 𝔨, π X = ρ X) ∧
      ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : 𝔲),
        (harrisUnitaryStabilizerPair n I d).IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
          HasDerivAt (fun t => ℓ (κ (γ t) v)) (ℓ (π X v)) 0 := by
  obtain ⟨π, hπ⟩ := exists_harrisCompactExtension d (ρ : 𝔨 →ₗ[ℂ] Module.End ℂ V)
  refine ⟨π, hπ, fun γ X hγ v ℓ => ?_⟩
  have hcomp := harrisUnitaryStabilizerPair_isCompatible (n := n) (I := I) (d := d) hn
  have hX : X ∈ 𝔨 := hcomp.tangent_mem_kAlgebra γ X hγ
  rw [show π X = ρ ⟨X, hX⟩ from hπ ⟨X, hX⟩]
  exact hκ γ X hX hγ v ℓ

/-- A subspace stable under the compact group is stable under the compact Lie algebra, for an
action differentiable along tangent curves. -/
theorem harrisUnitaryCompactLie_mapsTo (hn : 0 < n)
    (κ : Representation ℂ (harrisUnitaryCompact n I d) V) (ρ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hκ : ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : 𝔲) (hX : X ∈ 𝔨),
      (harrisUnitaryStabilizerPair n I d).IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (κ (γ t) v)) (ℓ (ρ ⟨X, hX⟩ v)) 0)
    (R : Submodule ℂ V) (hR : ∀ g, ∀ v ∈ R, κ g v ∈ R) (X : 𝔨) :
    ∀ v ∈ R, ρ X v ∈ R := by
  obtain ⟨π, hπ, hκ'⟩ := exists_harrisCompactLinearExtension d hn κ ρ hκ
  obtain ⟨X, hXk⟩ := X
  rw [← hπ ⟨X, hXk⟩]
  change ∀ v ∈ R, π X v ∈ R
  have hcomp := harrisUnitaryStabilizerPair_isCompatible (n := n) (I := I) (d := d) hn
  have hspan := hcomp.kAlgebra_le_span_tangent X hXk
  clear hπ hXk
  induction hspan using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨γ, hγ⟩ := hY
    intro v hv
    by_contra hnot
    obtain ⟨ℓ, hℓ, hle⟩ := Submodule.exists_le_ker_of_notMem hnot
    have hd := hκ' γ Y hγ v ℓ
    have hconst : (fun t => ℓ (κ (γ t) v)) = fun _ => (0 : ℂ) :=
      funext fun t => hle (hR (γ t) v hv)
    rw [hconst] at hd
    exact hℓ (hd.unique (hasDerivAt_const 0 0))
  | zero =>
    intro v _
    rw [map_zero, LinearMap.zero_apply]
    exact R.zero_mem
  | add Y Z _ _ hY hZ =>
    intro v hv
    rw [map_add, LinearMap.add_apply]
    exact R.add_mem (hY v hv) (hZ v hv)
  | smul a Y _ hY =>
    intro v hv
    rw [map_smul, LinearMap.smul_apply]
    exact R.smul_mem a (hY v hv)

open SpecialLinearWeights in
/-- A nonzero finite-dimensional subspace stable under the compact Lie algebra contains a
highest weight vector for the compact Lie algebra: an eigenvector of the grading of maximal real
eigenvalue that is a common eigenvector of the diagonal. -/
theorem exists_isHarrisCompactHighest (ρ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (c : I → Fin n → ℤ) (R : Submodule ℂ V) [FiniteDimensional ℂ R] (hR : R ≠ ⊥)
    (hst : ∀ X : 𝔨, ∀ v ∈ R, ρ X v ∈ R) :
    ∃ x ∈ R, x ≠ 0 ∧ ∃ μ, IsHarrisCompactHighest d ρ c μ x := by
  classical
  let H := harrisCompactGrading d c
  let Ed (i : I) (a : Fin n) : 𝔨 := ⟨harrisUnitaryUnit i a a, harrisUnitaryUnit_diag_mem_compactLie d i a⟩
  let T (X : 𝔨) : Module.End ℂ R := (ρ X).restrict (fun v hv => hst X v hv)
  let A := T H
  have : Nontrivial R := Submodule.nontrivial_iff_ne_bot.mpr hR
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue A
  have hfin := Module.End.finite_hasEigenvalue A
  obtain ⟨lam, hlam, hmax⟩ := hfin.toFinset.exists_max_image Complex.re
    ⟨a, hfin.mem_toFinset.mpr ha⟩
  rw [Set.Finite.mem_toFinset] at hlam
  let S := A.eigenspace lam
  have hS : S ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hlam
  let D (p : I × Fin n) : Module.End ℂ R := T (Ed p.1 p.2)
  have hD (p q : I × Fin n) : Commute (D p) (D q) := by
    have hbr : ⁅Ed p.1 p.2, Ed q.1 q.2⁆ = 0 := by
      apply Subtype.ext
      rw [LieSubalgebra.coe_bracket]
      exact lie_harrisUnitaryUnit_diag p.1 q.1 p.2 q.2
    have hc := commute_of_lie_eq_zero ρ hbr
    refine LinearMap.ext fun u => Subtype.ext ?_
    change ρ _ (ρ _ u) = ρ _ (ρ _ u)
    exact congrArg (fun f : Module.End ℂ V => f u) hc.eq
  have hDS : ∀ p ∈ (Finset.univ : Finset (I × Fin n)), ∀ u ∈ S, D p u ∈ S := by
    intro p _ u hu
    have hc : ⁅H, Ed p.1 p.2⁆ = 0 := by
      apply Subtype.ext
      rw [LieSubalgebra.coe_bracket]
      change ⁅harrisUnitaryGrading c, harrisUnitaryUnit p.1 p.2 p.2⁆ = (0 : 𝔲)
      rw [lie_harrisUnitaryGrading_unit, sub_self, Int.cast_zero, zero_smul]
    have hcomm := commute_of_lie_eq_zero ρ hc
    rw [Module.End.mem_eigenspace_iff] at hu ⊢
    apply Subtype.ext
    change ρ H (ρ _ u) = lam • ρ _ u
    have h1 : ρ H u = lam • (u : V) := congrArg Subtype.val hu
    rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, h1, map_smul]
  obtain ⟨y, hyS, hy0, hyw⟩ := exists_common_eigenvector D hD Finset.univ S hS hDS
  choose μ hμ using fun (i : I) (a : Fin n) => hyw (i, a) (Finset.mem_univ _)
  have hyH : ρ H y = lam • (y : V) := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hyS)
  have hyμ (i : I) (a : Fin n) : ρ (Ed i a) y = μ i a • (y : V) :=
    congrArg Subtype.val (hμ i a)
  refine ⟨y, y.2, fun h => hy0 (Subtype.ext h), μ, ?_, ?_⟩
  · intro X hpos
    conv_lhs => rw [eq_sum_harrisCompactUnit d X]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨⟨i, a', b⟩, hq⟩ := q
    by_cases hab : c i a' ≤ c i b
    · rw [hpos i a' b hab, zero_smul]
    suffices h : ρ (harrisCompactUnit d ⟨(i, a', b), hq⟩) y = 0 by rw [h, smul_zero]
    by_contra hne
    have hbr : ρ H * ρ (harrisCompactUnit d ⟨(i, a', b), hq⟩) -
        ρ (harrisCompactUnit d ⟨(i, a', b), hq⟩) * ρ H =
        ((c i a' - c i b : ℤ) : ℂ) • ρ (harrisCompactUnit d ⟨(i, a', b), hq⟩) := by
      rw [map_lie_eq, lie_harrisCompactGrading_unit, map_smul]
    have he := eigen_shift hbr hyH
    let w : R := T (harrisCompactUnit d ⟨(i, a', b), hq⟩) y
    have hw : A w = (lam + ((c i a' - c i b : ℤ) : ℂ)) • w := Subtype.ext he
    have hw0 : w ≠ 0 := fun h => hne (congrArg Subtype.val h)
    have hev : A.HasEigenvalue (lam + ((c i a' - c i b : ℤ) : ℂ)) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hw, hw0⟩)
    have hle := hmax _ (hfin.mem_toFinset.mpr hev)
    have hlt : (0 : ℝ) < ((c i a' - c i b : ℤ) : ℝ) := by
      have : c i b < c i a' := lt_of_not_ge hab
      exact_mod_cast sub_pos.mpr this
    simp only [Complex.add_re, Complex.intCast_re] at hle
    linarith
  · intro X hX
    conv_lhs => rw [eq_sum_harrisCompactDiag d hX]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [hyμ, smul_smul, mul_comm]

/-- The grade `c i a - c i b` of the compact matrix unit `E_ab` at `i`, its eigenvalue for the
adjoint action of the grading. -/
def harrisCompactGrade (c : I → Fin n → ℤ) (q : HarrisCompactCoord (n := n) d) : ℝ :=
  ((c q.1.1 q.1.2.1 - c q.1.1 q.1.2.2 : ℤ) : ℝ)

/-- In the submodule generated under the compact Lie algebra by a highest weight vector `x` of
weight `μ`, for a grading `c` injective at every factor, an eigenvector of the grading with the
eigenvalue `∑ μ c` of `x` is a multiple of `x`, and an eigenvector with an eigenvalue of larger
real part is zero. -/
theorem isHarrisCompactHighest_cyclic (ρ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V) {c : I → Fin n → ℤ}
    (hc : ∀ i, Function.Injective (c i)) {μ : I → Fin n → ℂ} {x : V}
    (hx : IsHarrisCompactHighest d ρ c μ x) {u : V}
    (hu : u ∈ cyclicLieSubmodule ρ x) {lam : ℂ}
    (hlam : ρ (harrisCompactGrading d c) u = lam • u) :
    (lam = ∑ i, ∑ a, μ i a * (c i a : ℂ) → u ∈ Submodule.span ℂ {x}) ∧
      ((∑ i, ∑ a, μ i a * (c i a : ℂ)).re < lam.re → u = 0) := by
  classical
  let J := HarrisCompactCoord (n := n) d
  let e₀ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let height := harrisCompactGrade d c
  let e := (Tuple.sort (height ∘ e₀)).trans e₀
  let b := (harrisCompactBasis d).reindex e.symm
  let grade := height ∘ e
  have hgrade : Monotone grade := Tuple.monotone_sort (height ∘ e₀)
  have hb (i : Fin (Fintype.card J)) : b i = harrisCompactUnit d (e i) := by
    simp only [b, Basis.reindex_apply, Equiv.symm_symm]
    exact harrisCompactBasis_apply d (e i)
  let H := harrisCompactGrading d c
  have hbracket (i : Fin (Fintype.card J)) : ⁅H, b i⁆ = (grade i : ℂ) • b i := by
    rw [hb, lie_harrisCompactGrading_unit]
    simp only [grade, height, harrisCompactGrade, Function.comp_apply, Complex.ofReal_intCast]
  let lam₀ := ∑ i, ∑ a, μ i a * (c i a : ℂ)
  have hxH : ρ H x = lam₀ • x := by
    rw [hx.2 _ (harrisUnitaryGrading_diagonal c)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    change μ i a * (harrisUnitaryGrading c : 𝔲).matrices i a a = _
    rw [matrices_harrisUnitaryGrading, ite_eq_left rfl]
  have hline (i : Fin (Fintype.card J)) (hi : 0 ≤ grade i) :
      ρ (b i) x ∈ Submodule.span ℂ {x} := by
    rw [hb]
    have hi' : 0 ≤ harrisCompactGrade d c (e i) := hi
    generalize e i = q at hi' ⊢
    obtain ⟨⟨j, a, b'⟩, hq⟩ := q
    have h0 : (0 : ℤ) ≤ c j a - c j b' := by
      exact_mod_cast (show (0 : ℝ) ≤ ((c j a - c j b' : ℤ) : ℝ) from hi')
    by_cases hab : a = b'
    · subst hab
      have hdiag : ∀ (i' : I) (p q : Fin n), p ≠ q →
          ((harrisCompactUnit d ⟨(j, a, a), hq⟩ : 𝔨) : 𝔲).matrices i' p q = 0 := by
        intro i' p q hpq
        change (harrisUnitaryUnit j a a : 𝔲).matrices i' p q = 0
        rw [matrices_harrisUnitaryUnit, ite_eq_right_iff]
        rintro ⟨-, rfl, rfl⟩
        exact absurd rfl hpq
      rw [hx.2 _ hdiag]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    · have hlt : c j b' < c j a :=
        lt_of_le_of_ne (sub_nonneg.mp h0) (fun h => hab (hc j h.symm))
      rw [hx.1 _]
      · exact Submodule.zero_mem _
      · intro i' p q' hpq
        change (harrisUnitaryUnit j a b' : 𝔲).matrices i' p q' = 0
        rw [matrices_harrisUnitaryUnit, ite_eq_right_iff]
        rintro ⟨rfl, rfl, rfl⟩
        exact absurd hpq (not_le.mpr hlt)
  refine ⟨fun h => ?_, fun hre => ?_⟩
  · have hu' : ρ H u = lam₀ • u := by
      have h' : lam₀ = lam := h.symm
      rw [h']
      exact hlam
    exact mem_highestLine_of_mem_cyclicLieSubmodule ρ H lam₀ hxH hu' hu b grade hgrade
      hbracket hline
  · have hsup := cyclicLieSubmodule_le_highestLine_sup ρ x H lam₀ hxH b grade hgrade hbracket
      hline hu
    have hdisj := (Module.End.eigenspaces_iSupIndep (ρ H)).disjoint_biSup
      (y := {μ' : ℂ | μ' ≠ lam}) (x := lam) (by simp)
    have hu1 : u ∈ (ρ H).eigenspace lam := Module.End.mem_eigenspace_iff.mpr hlam
    have hle1 : Submodule.span ℂ {x} ≤ ⨆ μ' ∈ {μ' : ℂ | μ' ≠ lam}, (ρ H).eigenspace μ' := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hre' : lam₀.re < lam.re := hre
      have hne : lam₀ ≠ lam := fun h => by
        rw [h] at hre'
        exact lt_irrefl _ hre'
      exact (le_biSup (fun μ' => (ρ H).eigenspace μ') hne) (Module.End.mem_eigenspace_iff.mpr hxH)
    have hle2 : (⨆ μ' ∈ {μ' : ℂ | μ'.re < lam₀.re}, (ρ H).eigenspace μ') ≤
        ⨆ μ' ∈ {μ' : ℂ | μ' ≠ lam}, (ρ H).eigenspace μ' := by
      refine biSup_mono fun μ' hμ' => ?_
      intro h
      rw [Set.mem_ofPred_eq, h] at hμ'
      exact lt_asymm hμ' hre
    have hu2 := sup_le hle1 hle2 hsup
    exact (Submodule.disjoint_def.mp hdisj) u hu1 hu2

/-! ## Weights above a lowest weight -/

omit [DecidableEq I] in
/-- A weight `μ` obtained from `μ₀` by adding a natural combination of roots `e_a - e_b` with
`c i b < c i a` pairs with `c` to the pairing of `μ₀` plus a nonnegative integer, which vanishes
only for `μ = μ₀`. -/
theorem exists_pairing_eq_add_of_positive_roots {c : I → Fin n → ℤ} {μ₀ μ : I → Fin n → ℂ}
    {N : I → Fin n → Fin n → ℕ} (hN : ∀ i a b, c i a ≤ c i b → N i a b = 0)
    (hμ : ∀ i j, μ i j = μ₀ i j +
      ∑ a, ∑ b, (N i a b : ℂ) * ((if j = a then 1 else 0) - (if j = b then 1 else 0))) :
    ∃ s : ℤ, 0 ≤ s ∧
      (∑ i, ∑ j, μ i j * (c i j : ℂ)) = (∑ i, ∑ j, μ₀ i j * (c i j : ℂ)) + s ∧
      (s = 0 → μ = μ₀) := by
  classical
  let t (i : I) (a b : Fin n) : ℤ := (N i a b : ℤ) * (c i a - c i b)
  have ht (i : I) (a b : Fin n) : 0 ≤ t i a b := by
    by_cases h : c i a ≤ c i b
    · simp [t, hN i a b h]
    · exact mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))
  refine ⟨∑ i, ∑ a, ∑ b, t i a b, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => ht i a b, ?_, ?_⟩
  · have hj (i : I) : (∑ j, μ i j * (c i j : ℂ)) =
        (∑ j, μ₀ i j * (c i j : ℂ)) + ∑ a, ∑ b, ((t i a b : ℤ) : ℂ) := by
      simp only [hμ, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [mul_sub, sub_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, t]
      push_cast
      ring
    simp only [hj, Finset.sum_add_distrib]
    push_cast
    rfl
  · intro hs
    have hzero : ∀ i a b, t i a b = 0 := by
      intro i a b
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => ht i a b).mp hs i (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => ht i a b).mp h1 a (Finset.mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => ht i a b).mp h2 b (Finset.mem_univ _)
    have hN0 : ∀ i a b, N i a b = 0 := by
      intro i a b
      by_cases h : c i a ≤ c i b
      · exact hN i a b h
      · have := hzero i a b
        simp only [t, mul_eq_zero, Int.natCast_eq_zero, sub_eq_zero] at this
        rcases this with h' | h'
        · exact h'
        · exact absurd (le_of_eq h') h
    funext i j
    rw [hμ]
    simp [hN0]


variable {d}

omit [Fintype I] in
/-- The diagonal circle with exponents `c` has normalized differential the grading `c`, for an
action of the compact group differentiable along tangent curves. -/
theorem hasCircleDifferential_harrisCompactDiagonalCircle
    (κ : Representation ℂ (harrisUnitaryCompact n I d) V) (ρ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hκ : ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : 𝔲) (hX : X ∈ 𝔨),
      (harrisUnitaryStabilizerPair n I d).IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (κ (γ t) v)) (ℓ (ρ ⟨X, hX⟩ v)) 0)
    (c : I → Fin n → ℤ) :
    HasCircleDifferential (κ.comp (harrisUnitaryCompactDiagonalCircle d c))
      (ρ (harrisCompactGrading d c)) := by
  intro v ℓ
  have hX : Complex.I • harrisUnitaryGrading c ∈ 𝔨 :=
    (𝔨).smul_mem Complex.I (harrisCompactGrading d c).2
  have h := hκ (fun t => harrisUnitaryCompactDiagonalCircle d c (Circle.exp t))
    (Complex.I • harrisUnitaryGrading c) hX (isHarrisUnitaryTangent_diagonalCircle d c) v ℓ
  have he : (⟨Complex.I • harrisUnitaryGrading c, hX⟩ : 𝔨) = Complex.I • harrisCompactGrading d c :=
    rfl
  rw [he, map_smul, LinearMap.smul_apply] at h
  exact h

/-- **The lowest compact type.** Let the compact group act on `V` by `κ`, with every vector
finite and differential `π` along tangent curves, and let `c` be injective at every factor.
Suppose that the highest weight vectors of weight `μ₀` for the compact Lie algebra form the line
of `x₀ ≠ 0`, that `∑ μ₀ c = m`, and that every nonzero highest weight vector has a weight
`μ₀ + ∑ N (e_a - e_b)` with `N` natural and supported on the roots positive on `c`. Then the
subrepresentation generated by `x₀` is irreducible and finite-dimensional, its weight `m` space
for the diagonal circle of `c` is a line, and every other irreducible subrepresentation contains
a nonzero vector of a circle weight larger than `m`. -/
theorem harrisLowestCompactType (hn : 0 < n)
    (κ : Representation ℂ (harrisUnitaryCompact n I d) V) (ρ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hκ : ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : 𝔲) (hX : X ∈ 𝔨),
      (harrisUnitaryStabilizerPair n I d).IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (κ (γ t) v)) (ℓ (ρ ⟨X, hX⟩ v)) 0)
    (hfin : ∀ v, FiniteVectors.IsFiniteVector κ v)
    {c : I → Fin n → ℤ} (hc : ∀ i, Function.Injective (c i)) {μ₀ : I → Fin n → ℂ} {m : ℤ}
    (hm : ∑ i, ∑ a, μ₀ i a * (c i a : ℂ) = m)
    {x₀ : V} (hx₀ : x₀ ≠ 0) (hx₀h : IsHarrisCompactHighest d ρ c μ₀ x₀)
    (hline : ∀ y, IsHarrisCompactHighest d ρ c μ₀ y → y ∈ Submodule.span ℂ {x₀})
    (hbound : ∀ (μ : I → Fin n → ℂ) (y : V), y ≠ 0 → IsHarrisCompactHighest d ρ c μ y →
      ∃ N : I → Fin n → Fin n → ℕ, (∀ i a b, c i a ≤ c i b → N i a b = 0) ∧
        ∀ i j, μ i j = μ₀ i j +
          ∑ a, ∑ b, (N i a b : ℂ) * ((if j = a then 1 else 0) - (if j = b then 1 else 0))) :
    IsAtom (Cyclic.orbitSpan κ x₀) ∧ FiniteDimensional ℂ (Cyclic.orbitSpan κ x₀).toSubmodule ∧
      finrank ℂ (circleWeightSpace (V := (Cyclic.orbitSpan κ x₀).toSubmodule)
        (fun z => (Cyclic.orbitSpan κ x₀).toRepresentation
          (harrisUnitaryCompactDiagonalCircle d c z)) m) = 1 ∧
      ∀ R : Subrepresentation κ, IsAtom R → R ≠ Cyclic.orbitSpan κ x₀ →
        ∃ (k : ℤ) (x : V), m < k ∧ x ≠ 0 ∧ x ∈ R ∧
          x ∈ circleWeightSpace (V := V) (fun z => κ (harrisUnitaryCompactDiagonalCircle d c z)) k := by
  classical
  set T := Cyclic.orbitSpan κ x₀ with hTdef
  set γ := harrisUnitaryCompactDiagonalCircle d c with hγ
  set H : 𝔨 := harrisCompactGrading d c with hH
  have hcirc := hasCircleDifferential_harrisCompactDiagonalCircle κ ρ hκ c
  have hcw (k : ℤ) : circleWeightSpace (fun z => κ (γ z)) k = (ρ H).eigenspace (k : ℂ) :=
    hcirc.circleWeightSpace_eq_eigenspace k
  have hx₀T : x₀ ∈ T := Cyclic.mem_orbitSpan κ x₀
  have hTfin : FiniteDimensional ℂ T.toSubmodule := hfin x₀
  have hstab (R : Subrepresentation κ) : ∀ X : 𝔨, ∀ v ∈ R.toSubmodule, ρ X v ∈ R.toSubmodule :=
    harrisUnitaryCompactLie_mapsTo d hn κ ρ hκ R.toSubmodule
      (fun g v hv => R.apply_mem_toSubmodule g hv)
  let W := cyclicLieSubmodule ρ x₀
  have hWT : W ≤ T.toSubmodule :=
    cyclicLieSubmodule_le_of_stable ρ hx₀T (fun X v hv => hstab T X v hv)
  have hWfin : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWT
  have hTW : T.toSubmodule ≤ W := by
    obtain ⟨π, hπ, hκ'⟩ := exists_harrisCompactLinearExtension d hn κ ρ hκ
    let Wrep : Subrepresentation κ := ⟨W, fun g v hv =>
      harrisUnitaryCompact_mapsTo_of_lie d κ π hκ' W
        (fun X hX v hv => by
          rw [show π X = ρ ⟨X, hX⟩ from hπ ⟨X, hX⟩]
          exact cyclicLieSubmodule_stable ρ x₀ ⟨X, hX⟩ hv) g hv⟩
    exact Cyclic.orbitSpan_le κ x₀ (P := Wrep) (mem_cyclicLieSubmodule ρ x₀)
  have hkey : ∀ y ∈ T.toSubmodule, ∀ lam : ℂ, ρ H y = lam • y →
      (lam = (m : ℂ) → y ∈ Submodule.span ℂ {x₀}) ∧ ((m : ℝ) < lam.re → y = 0) := by
    intro y hy lam hlam
    have h := isHarrisCompactHighest_cyclic d ρ hc hx₀h (hTW hy) hlam
    rw [hm] at h
    exact ⟨h.1, fun hlt => h.2 (by rwa [Complex.intCast_re])⟩
  have hdiagH : ∀ (i : I) (a b : Fin n), a ≠ b → (H : 𝔲).matrices i a b = 0 :=
    harrisUnitaryGrading_diagonal c
  have hpair (μ : I → Fin n → ℂ) :
      (∑ i, ∑ a, μ i a * (H : 𝔲).matrices i a a) = ∑ i, ∑ a, μ i a * (c i a : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    change μ i a * (harrisUnitaryGrading c : 𝔲).matrices i a a = _
    rw [matrices_harrisUnitaryGrading, ite_eq_left rfl]
  have hx₀H : ρ H x₀ = (m : ℂ) • x₀ := by
    rw [hx₀h.2 H hdiagH, hpair, hm]
  have hmemR (R : Subrepresentation κ) {z : V} (hzR : z ∈ R) (hz0 : z ≠ 0)
      (hz : z ∈ Submodule.span ℂ {x₀}) : T ≤ R := by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have ht : t ≠ 0 := fun h => hz0 (by rw [h, zero_smul])
    have hx : x₀ ∈ R := by
      have := R.toSubmodule.smul_mem t⁻¹ hzR
      rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
    exact Cyclic.orbitSpan_le κ x₀ hx
  have hhigh : ∀ R : Subrepresentation κ, R ≠ ⊥ → ∃ z ∈ R, z ≠ 0 ∧ ∃ s : ℤ, 0 ≤ s ∧
      ρ H z = ((m + s : ℤ) : ℂ) • z ∧ (s = 0 → T ≤ R) := by
    intro R hR
    have hR' : R.toSubmodule ≠ ⊥ := fun h => hR (Subrepresentation.ext h)
    obtain ⟨y, hyR, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR'
    let O := Cyclic.orbitSpan κ y
    have hOfin : FiniteDimensional ℂ O.toSubmodule := hfin y
    have hOR : O.toSubmodule ≤ R.toSubmodule := FiniteVectors.orbitSpan_le κ y R hyR
    have hOne : O.toSubmodule ≠ ⊥ := fun h => hy0 (by
      have := Cyclic.mem_orbitSpan κ y
      change y ∈ O.toSubmodule at this
      rw [h] at this
      exact (Submodule.mem_bot ℂ).mp this)
    obtain ⟨z, hzO, hz0, μ, hz⟩ := exists_isHarrisCompactHighest d ρ c O.toSubmodule hOne (hstab O)
    obtain ⟨N, hN, hμ⟩ := hbound μ z hz0 hz
    obtain ⟨s, hs0, hsum, hseq⟩ := exists_pairing_eq_add_of_positive_roots hN hμ
    refine ⟨z, hOR hzO, hz0, s, hs0, ?_, fun h0 => ?_⟩
    · rw [hz.2 H hdiagH, hpair, hsum, hm]
      push_cast
      rfl
    · have he := hseq h0
      subst he
      exact hmemR R (hOR hzO) hz0 (hline z hz)
  have hTne : T ≠ ⊥ := fun h => hx₀ (by
    have := hx₀T
    rw [h] at this
    exact (Submodule.mem_bot ℂ).mp this)
  refine ⟨⟨hTne, fun R hRT => ?_⟩, hTfin, ?_, fun R hR hRT => ?_⟩
  · by_contra hR
    obtain ⟨z, hzR, hz0, s, hs0, hzH, hle⟩ := hhigh R hR
    rcases hs0.eq_or_lt with hs | hs
    · exact absurd (hle hs.symm) (not_le_of_gt hRT)
    · apply hz0
      refine (hkey z (hRT.le hzR) _ hzH).2 ?_
      rw [Complex.intCast_re]
      exact_mod_cast lt_add_of_pos_right m hs
  · let x₀' : T.toSubmodule := ⟨x₀, hx₀T⟩
    have hTm : circleWeightSpace (V := T.toSubmodule) (fun z => T.toRepresentation (γ z)) m =
        Submodule.span ℂ {x₀'} := by
      apply le_antisymm
      · intro y hy
        have hyV : (y : V) ∈ circleWeightSpace (fun z => κ (γ z)) m := by
          rw [mem_circleWeightSpace] at hy ⊢
          intro z
          exact congrArg Subtype.val (hy z)
        rw [hcw, Module.End.mem_eigenspace_iff] at hyV
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp ((hkey y y.2 m hyV).1 rfl)
        exact Submodule.mem_span_singleton.mpr ⟨t, Subtype.ext ht⟩
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : x₀ ∈ circleWeightSpace (fun z => κ (γ z)) m := by
          rw [hcw]
          exact Module.End.mem_eigenspace_iff.mpr hx₀H
        change x₀' ∈ circleWeightSpace _ m
        rw [mem_circleWeightSpace]
        intro z
        exact Subtype.ext (mem_circleWeightSpace.mp hx z)
    rw [hTm, finrank_span_singleton]
    exact fun h => hx₀ (congrArg Subtype.val h)
  · obtain ⟨z, hzR, hz0, s, hs0, hzH, hle⟩ := hhigh R hR.1
    rcases hs0.eq_or_lt with hs | hs
    · exact absurd ((hR.le_iff.mp (hle hs.symm)).resolve_left hTne).symm hRT
    · refine ⟨m + s, z, lt_add_of_pos_right m hs, hz0, hzR, ?_⟩
      rw [hcw]
      exact Module.End.mem_eigenspace_iff.mpr hzH

/-! ## Irreducible compact types with matching highest vectors -/

variable (d) in
/-- A basis of the compact Lie algebra by compact matrix units, ordered by their grades for `c`. -/
theorem exists_harrisCompactGradedBasis (c : I → Fin n → ℤ) :
    ∃ (m : ℕ) (b : Basis (Fin m) ℂ 𝔨) (grade : Fin m → ℝ), Monotone grade ∧
      (∀ i, ⁅harrisCompactGrading d c, b i⁆ = (grade i : ℂ) • b i) ∧
      ∀ i, ∃ q : HarrisCompactCoord (n := n) d,
        b i = harrisCompactUnit d q ∧ grade i = harrisCompactGrade d c q := by
  classical
  let J := HarrisCompactCoord (n := n) d
  let e₀ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let height := harrisCompactGrade d c
  let e := (Tuple.sort (height ∘ e₀)).trans e₀
  refine ⟨Fintype.card J, (harrisCompactBasis d).reindex e.symm, height ∘ e,
    Tuple.monotone_sort (height ∘ e₀), fun i => ?_, fun i => ⟨e i, ?_, rfl⟩⟩
  · simp only [Basis.reindex_apply, Equiv.symm_symm, harrisCompactBasis_apply,
      lie_harrisCompactGrading_unit, Function.comp_apply, height, harrisCompactGrade,
      Complex.ofReal_intCast]
  · simp only [Basis.reindex_apply, Equiv.symm_symm, harrisCompactBasis_apply]

/-- A compact matrix unit of nonnegative grade acts on a highest weight vector by a scalar:
by `μ i a` for the diagonal unit `E_aa` at `i` and by `0` otherwise. -/
theorem isHarrisCompactHighest_unit_of_nonneg (ρ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V) {c : I → Fin n → ℤ}
    (hc : ∀ i, Function.Injective (c i)) {μ : I → Fin n → ℂ} {x : V}
    (hx : IsHarrisCompactHighest d ρ c μ x) (q : HarrisCompactCoord (n := n) d)
    (hq : 0 ≤ harrisCompactGrade d c q) :
    ρ (harrisCompactUnit d q) x =
      (if q.1.2.1 = q.1.2.2 then μ q.1.1 q.1.2.1 else 0) • x := by
  obtain ⟨⟨j, a, b'⟩, hqk⟩ := q
  have h0 : (0 : ℤ) ≤ c j a - c j b' := by
    exact_mod_cast (show (0 : ℝ) ≤ ((c j a - c j b' : ℤ) : ℝ) from hq)
  by_cases hab : a = b'
  · subst hab
    have hdiag : ∀ (i' : I) (p q : Fin n), p ≠ q →
        ((harrisCompactUnit d ⟨(j, a, a), hqk⟩ : 𝔨) : 𝔲).matrices i' p q = 0 := by
      intro i' p q hpq
      change (harrisUnitaryUnit j a a : 𝔲).matrices i' p q = 0
      rw [matrices_harrisUnitaryUnit, ite_eq_right_iff]
      rintro ⟨-, rfl, rfl⟩
      exact absurd rfl hpq
    rw [hx.2 _ hdiag, ite_eq_left rfl]
    congr 1
    rw [Finset.sum_eq_single j (fun i _ hi => Finset.sum_eq_zero fun p _ => by
        change μ i p * (harrisUnitaryUnit j a a : 𝔲).matrices i p p = 0
        rw [matrices_harrisUnitaryUnit, ite_eq_right (fun h => hi h.1), mul_zero]) (by simp)]
    rw [Finset.sum_eq_single a (fun p _ hp => by
        change μ j p * (harrisUnitaryUnit j a a : 𝔲).matrices j p p = 0
        rw [matrices_harrisUnitaryUnit, ite_eq_right (fun h => hp h.2.1.symm), mul_zero])
      (by simp)]
    change μ j a * (harrisUnitaryUnit j a a : 𝔲).matrices j a a = μ j a
    rw [matrices_harrisUnitaryUnit, ite_eq_left ⟨rfl, rfl, rfl⟩, mul_one]
  · have hlt : c j b' < c j a :=
      lt_of_le_of_ne (sub_nonneg.mp h0) (fun h => hab (hc j h.symm))
    rw [ite_eq_right hab, zero_smul]
    apply hx.1
    intro i' p q' hpq
    change (harrisUnitaryUnit j a b' : 𝔲).matrices i' p q' = 0
    rw [matrices_harrisUnitaryUnit, ite_eq_right_iff]
    rintro ⟨rfl, rfl, rfl⟩
    exact absurd hpq (not_le.mpr hlt)

omit [Fintype I] in
/-- The restriction of the compact Lie algebra action to a stable subrepresentation
differentiates the restricted group action along tangent curves. -/
theorem hasDerivAt_harrisCompactRestrict
    (κ : Representation ℂ (harrisUnitaryCompact n I d) V) (ρ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hκ : ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : 𝔲) (hX : X ∈ 𝔨),
      (harrisUnitaryStabilizerPair n I d).IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (κ (γ t) v)) (ℓ (ρ ⟨X, hX⟩ v)) 0)
    (R : Subrepresentation κ) (hR : ∀ X : 𝔨, ∀ v ∈ R.toSubmodule, ρ X v ∈ R.toSubmodule) :
    ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : 𝔲) (hX : X ∈ 𝔨),
      (harrisUnitaryStabilizerPair n I d).IsTangent γ X →
        ∀ (v : R.toSubmodule) (ℓ : R.toSubmodule →ₗ[ℂ] ℂ),
          HasDerivAt (fun t => ℓ (R.toRepresentation (γ t) v))
            (ℓ (HarishChandraPair.restrictLieAction ρ R.toSubmodule hR ⟨X, hX⟩ v)) 0 := by
  intro γ X hX hγ v ℓ
  obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend (p := R.toSubmodule) ℓ
  have he (w : R.toSubmodule) : ℓ w = ℓ' w := (LinearMap.congr_fun hℓ' w).symm
  simp only [he]
  exact hκ γ X hX hγ v ℓ'

/-- A finite-dimensional irreducible subrepresentation of the compact group is irreducible
under the compact Lie algebra. -/
theorem isIrreducibleLieRepresentation_harrisCompactRestrict (hn : 0 < n)
    (κ : Representation ℂ (harrisUnitaryCompact n I d) V) (ρ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hκ : ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : 𝔲) (hX : X ∈ 𝔨),
      (harrisUnitaryStabilizerPair n I d).IsTangent γ X → ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (κ (γ t) v)) (ℓ (ρ ⟨X, hX⟩ v)) 0)
    (R : Subrepresentation κ) [FiniteDimensional ℂ R.toSubmodule] (hRa : IsAtom R)
    (hR : ∀ X : 𝔨, ∀ v ∈ R.toSubmodule, ρ X v ∈ R.toSubmodule) :
    IsIrreducibleLieRepresentation (HarishChandraPair.restrictLieAction ρ R.toSubmodule hR) := by
  classical
  have hRne : R.toSubmodule ≠ ⊥ := fun h => hRa.1 (Subrepresentation.ext h)
  refine ⟨(Submodule.nontrivial_iff_ne_bot (p := R.toSubmodule)).mpr hRne, fun W' hW' => ?_⟩
  let W := W'.map R.toSubmodule.subtype
  have hWst : ∀ X : 𝔨, ∀ v ∈ W, ρ X v ∈ W := by
    rintro X _ ⟨w, hw, rfl⟩
    exact ⟨_, hW' X w hw, rfl⟩
  have hWfin : FiniteDimensional ℂ W := Module.Finite.map W' _
  obtain ⟨π, hπ, hκ'⟩ := exists_harrisCompactLinearExtension d hn κ ρ hκ
  let Wrep : Subrepresentation κ := ⟨W, fun g v hv =>
    harrisUnitaryCompact_mapsTo_of_lie d κ π hκ' W
      (fun X hX v hv => by
        rw [show π X = ρ ⟨X, hX⟩ from hπ ⟨X, hX⟩]
        exact hWst ⟨X, hX⟩ v hv) g hv⟩
  have hle : Wrep ≤ R := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  rcases hRa.le_iff.mp hle with h | h
  · left
    rw [eq_bot_iff]
    intro w hw
    have : (w : V) ∈ Wrep := ⟨w, hw, rfl⟩
    rw [h] at this
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext ((Submodule.mem_bot ℂ).mp this))
  · right
    rw [eq_top_iff]
    intro w _
    have : (w : V) ∈ Wrep := by rw [h]; exact w.2
    obtain ⟨w', hw', he⟩ := this
    rwa [Subtype.ext he] at hw'

/-- **Matching highest vectors.** Two finite-dimensional irreducible subrepresentations of the
compact group, for actions differentiated by actions of the compact Lie algebra, that contain
nonzero highest weight vectors of the same weight for a grading injective at every factor are
equivalent. -/
theorem nonempty_equiv_of_isHarrisCompactHighest (hn : 0 < n)
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (κ₁ : Representation ℂ (harrisUnitaryCompact n I d) V₁) (ρ₁ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V₁)
    (hκ₁ : ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : 𝔲) (hX : X ∈ 𝔨),
      (harrisUnitaryStabilizerPair n I d).IsTangent γ X → ∀ (v : V₁) (ℓ : V₁ →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (κ₁ (γ t) v)) (ℓ (ρ₁ ⟨X, hX⟩ v)) 0)
    (κ₂ : Representation ℂ (harrisUnitaryCompact n I d) V₂) (ρ₂ : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ V₂)
    (hκ₂ : ∀ (γ : ℝ → harrisUnitaryCompact n I d) (X : 𝔲) (hX : X ∈ 𝔨),
      (harrisUnitaryStabilizerPair n I d).IsTangent γ X → ∀ (v : V₂) (ℓ : V₂ →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => ℓ (κ₂ (γ t) v)) (ℓ (ρ₂ ⟨X, hX⟩ v)) 0)
    (T₁ : Subrepresentation κ₁) (T₂ : Subrepresentation κ₂)
    [FiniteDimensional ℂ T₁.toSubmodule] [FiniteDimensional ℂ T₂.toSubmodule]
    (h₁ : IsAtom T₁) (h₂ : IsAtom T₂) {c : I → Fin n → ℤ} (hc : ∀ i, Function.Injective (c i))
    {μ : I → Fin n → ℂ} {x₁ : V₁} (hx₁T : x₁ ∈ T₁) (hx₁ : x₁ ≠ 0)
    (hx₁h : IsHarrisCompactHighest d ρ₁ c μ x₁) {x₂ : V₂} (hx₂T : x₂ ∈ T₂) (hx₂ : x₂ ≠ 0)
    (hx₂h : IsHarrisCompactHighest d ρ₂ c μ x₂) :
    Nonempty (T₁.toRepresentation.Equiv T₂.toRepresentation) := by
  classical
  have hs₁ := harrisUnitaryCompactLie_mapsTo d hn κ₁ ρ₁ hκ₁ T₁.toSubmodule
    (fun g v hv => T₁.apply_mem_toSubmodule g hv)
  have hs₂ := harrisUnitaryCompactLie_mapsTo d hn κ₂ ρ₂ hκ₂ T₂.toSubmodule
    (fun g v hv => T₂.apply_mem_toSubmodule g hv)
  let σ₁ := HarishChandraPair.restrictLieAction ρ₁ T₁.toSubmodule hs₁
  let σ₂ := HarishChandraPair.restrictLieAction ρ₂ T₂.toSubmodule hs₂
  have hirr₁ := isIrreducibleLieRepresentation_harrisCompactRestrict hn κ₁ ρ₁ hκ₁ T₁ h₁ hs₁
  have hirr₂ := isIrreducibleLieRepresentation_harrisCompactRestrict hn κ₂ ρ₂ hκ₂ T₂ h₂ hs₂
  obtain ⟨m, b, grade, hgrade, hbracket, hb⟩ := exists_harrisCompactGradedBasis d c
  let H := harrisCompactGrading d c
  let lam := ∑ i, ∑ a, μ i a * (c i a : ℂ)
  have hpair : (∑ i, ∑ a, μ i a * ((H : 𝔨) : 𝔲).matrices i a a) = lam := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    change μ i a * (harrisUnitaryGrading c : 𝔲).matrices i a a = _
    rw [matrices_harrisUnitaryGrading, ite_eq_left rfl]
  let y₁ : T₁.toSubmodule := ⟨x₁, hx₁T⟩
  let y₂ : T₂.toSubmodule := ⟨x₂, hx₂T⟩
  have hy₁ : σ₁ H y₁ = lam • y₁ := by
    apply Subtype.ext
    change ρ₁ H x₁ = lam • x₁
    rw [hx₁h.2 _ (harrisUnitaryGrading_diagonal c), hpair]
  have hy₂ : σ₂ H y₂ = lam • y₂ := by
    apply Subtype.ext
    change ρ₂ H x₂ = lam • x₂
    rw [hx₂h.2 _ (harrisUnitaryGrading_diagonal c), hpair]
  have hscalar (i : Fin m) (hi : 0 ≤ grade i) :
      ∃ s : ℂ, σ₁ (b i) y₁ = s • y₁ ∧ σ₂ (b i) y₂ = s • y₂ := by
    obtain ⟨q, hbq, hgq⟩ := hb i
    have hq : 0 ≤ harrisCompactGrade d c q := hgq ▸ hi
    refine ⟨if q.1.2.1 = q.1.2.2 then μ q.1.1 q.1.2.1 else 0, Subtype.ext ?_, Subtype.ext ?_⟩
    · change ρ₁ (b i) x₁ = _
      rw [hbq]
      exact isHarrisCompactHighest_unit_of_nonneg ρ₁ hc hx₁h q hq
    · change ρ₂ (b i) x₂ = _
      rw [hbq]
      exact isHarrisCompactHighest_unit_of_nonneg ρ₂ hc hx₂h q hq
  obtain ⟨e, -, he⟩ := exists_intertwiner_of_matching_highest_vectors σ₁ σ₂ hirr₁ hirr₂ y₁ y₂
    (fun h => hx₁ (congrArg Subtype.val h)) (fun h => hx₂ (congrArg Subtype.val h))
    H lam hy₁ hy₂ b grade hgrade hbracket hscalar
  have hd₁ := hasDerivAt_harrisCompactRestrict κ₁ ρ₁ hκ₁ T₁ hs₁
  have hd₂ := hasDerivAt_harrisCompactRestrict κ₂ ρ₂ hκ₂ T₂ hs₂
  obtain ⟨π₁, hπ₁, hκ₁'⟩ := exists_harrisCompactLinearExtension d hn T₁.toRepresentation σ₁ hd₁
  obtain ⟨π₂, hπ₂, hκ₂'⟩ := exists_harrisCompactLinearExtension d hn T₂.toRepresentation σ₂ hd₂
  have hint := harrisUnitaryCompact_intertwines_of_lie d T₁.toRepresentation T₂.toRepresentation
    π₁ π₂ hκ₁' hκ₂' (e : T₁.toSubmodule →ₗ[ℂ] T₂.toSubmodule) (fun X hX v => by
      rw [hπ₁ ⟨X, hX⟩, hπ₂ ⟨X, hX⟩]
      exact he ⟨X, hX⟩ v)
  exact ⟨Representation.Equiv.mk e (fun g => LinearMap.ext fun v => hint g v)⟩

end Langlands.Shimura
