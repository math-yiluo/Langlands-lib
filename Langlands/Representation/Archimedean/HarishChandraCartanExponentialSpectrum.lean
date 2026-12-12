import Langlands.Algebra.ComplexifiedCartan
import Langlands.Algebra.HarishChandra.CartanFixedAutomorphism
import Langlands.Representation.Archimedean.HarishChandraComplexAdjointBasis
import Langlands.Representation.Archimedean.HarishChandraExponentialFixedSpace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

noncomputable section

open LieAlgebra LieModule LieSubalgebra Module NormedSpace Polynomial
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.Archimedean

open Langlands.Algebra.HarishChandra Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G

/-- Every fixed real subalgebra remains fixed by the complex adjoint action
    after scalar extension. -/
theorem complexAdjointLieEquiv_eq_self_of_mem_complexification (a : G)
    {C : LieSubalgebra ℝ 𝔤} (hC : C ≤ realAdjointFixedSubalgebra I a)
    (x : C.complexification) :
    complexAdjointLieEquiv I a (x : 𝔤ℂ) = (x : 𝔤ℂ) := by
  obtain ⟨u, v, hx⟩ := (C.mem_complexification_iff _).mp x.2
  have hfix (z : C) : groupTangentConjugation I a (z : 𝔤) = (z : 𝔤) :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp (hC z.2))
  change complexGroupAdjoint I a (x : 𝔤ℂ) = (x : 𝔤ℂ)
  rw [hx, map_add]
  simp only [complexGroupAdjoint, LinearMap.baseChange_tmul, ContinuousLinearMap.coe_coe, hfix]

variable {ι : Type*}

/-- The spectral value at a Cartan weight is the value of the base
    automorphism on its weight vector times the exponential of the weight. -/
def cartanExponentialAdjointEigenvalue (a : G) {C : LieSubalgebra ℝ 𝔤}
    (c : CartanWeightBasis C.complexification ι) (x : C) (i : ι) : ℂ :=
  c.fixedAutomorphismEigenvalue (complexAdjointLieEquiv I a) i *
    Complex.exp (c.weight i (C.complexificationOfReal x))

variable [Fintype ι] [DecidableEq ι] [I.Boundaryless] [T2Space G]

omit [I.Boundaryless] [T2Space G] in
private theorem toMatrix_ad_cartan_weightBasis {C : LieSubalgebra ℂ 𝔤ℂ}
    (c : CartanWeightBasis C ι) (x : C) :
    LinearMap.toMatrix c.basis c.basis (ad ℂ 𝔤ℂ (x : 𝔤ℂ)) =
      Matrix.diagonal (fun i => c.weight i x) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  have h := (mem_weightSpace (⇑(c.weight j)) (c.basis j)).mp (c.mem j) x
  change (ad ℂ 𝔤ℂ (x : 𝔤ℂ)) (c.basis j) = c.weight j x • c.basis j at h
  change c.basis.repr ((ad ℂ 𝔤ℂ (x : 𝔤ℂ)) (c.basis j)) i = _
  rw [h]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

omit [I.Boundaryless] [T2Space G] in
open Classical in
/-- The number of zero weights in the Cartan weight basis equals the
    Cartan dimension. -/
theorem card_zeroWeights_eq_finrank_cartan {C : LieSubalgebra ℂ 𝔤ℂ}
    (hR : CartanRootDecomposition C) (c : CartanWeightBasis C ι) :
    ((Finset.univ : Finset ι).filter (fun i => c.weight i = 0)).card = finrank ℂ C := by
  let s := (Finset.univ : Finset ι).filter (fun i => c.weight i = 0)
  have hspan : Submodule.span ℂ (c.basis '' (s : Set ι)) = C.toSubmodule := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      have h := c.mem i
      rw [(Finset.mem_filter.mp hi).2] at h
      change c.basis i ∈ (weightSpace 𝔤ℂ (0 : C → ℂ)).toSubmodule at h
      rwa [hR.zero_weight] at h
    · intro v hv
      rw [c.basis.mem_span_image]
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hn
      obtain ⟨x, hx⟩ : ∃ x : C, c.weight i x ≠ 0 := by
        by_contra! h
        exact hn (LinearMap.ext h)
      let T := ad ℂ 𝔤ℂ (x : 𝔤ℂ)
      have hv' : v ∈ weightSpace 𝔤ℂ (0 : C → ℂ) := by
        change v ∈ (weightSpace 𝔤ℂ (0 : C → ℂ)).toSubmodule
        rwa [hR.zero_weight]
      have hTv : T v = 0 := by
        have h := (mem_weightSpace (0 : C → ℂ) v).mp hv' x
        change ⁅(x : 𝔤ℂ), v⁆ = (0 : C → ℂ) x • v at h
        change ⁅(x : 𝔤ℂ), v⁆ = 0
        simpa only [Pi.zero_apply, zero_smul] using h
      have h := LinearMap.toMatrix_mulVec_repr c.basis c.basis T v
      change Matrix.mulVec (LinearMap.toMatrix c.basis c.basis (ad ℂ 𝔤ℂ (x : 𝔤ℂ))) (c.basis.repr v) =
        c.basis.repr (T v) at h
      rw [toMatrix_ad_cartan_weightBasis I c x, hTv, map_zero] at h
      have hh := congrFun h i
      rw [Matrix.mulVec_diagonal, Finsupp.zero_apply] at hh
      exact (Finsupp.mem_support_iff.mp hi) ((mul_eq_zero.mp hh).resolve_left hx)
  let b : s → 𝔤ℂ := fun i => c.basis i.val
  have hb : LinearIndependent ℂ b := c.basis.linearIndependent.comp _ Subtype.val_injective
  have hr : Set.range b = c.basis '' (s : Set ι) := by
    change Set.range (c.basis ∘ Subtype.val) = _
    rw [Set.range_comp, Subtype.range_coe]
  have hd := finrank_span_eq_card hb
  rw [hr, hspan, Fintype.card_coe] at hd
  exact hd.symm

set_option maxHeartbeats 1500000 in
/-- In a Cartan weight basis the adjoint matrix of the translated
    exponential is diagonal with the shifted exponential weight values. -/
theorem complexAdjointMatrixInBasis_mul_boundarylessExponential_eq_diagonal
    (a : G) {C : LieSubalgebra ℝ 𝔤} (hC : C ≤ realAdjointFixedSubalgebra I a)
    (hR : CartanRootDecomposition C.complexification)
    (c : CartanWeightBasis C.complexification ι) (x : C) :
    complexAdjointMatrixInBasis I c.basis (a * boundarylessExponential (G := G) I (x : 𝔤)) =
      Matrix.diagonal (cartanExponentialAdjointEigenvalue I a c x) := by
  let A := complexAdjointLieEquiv I a
  have hA : complexAdjointMatrixInBasis I c.basis a =
      Matrix.diagonal (c.fixedAutomorphismEigenvalue A) :=
    c.toMatrix_of_fixes A hR (complexAdjointLieEquiv_eq_self_of_mem_complexification I a hC)
  have hX : LinearMap.toMatrix c.basis c.basis (ad ℂ 𝔤ℂ ((1 : ℂ) ⊗ₜ[ℝ] (x : 𝔤))) =
      Matrix.diagonal (fun i => c.weight i (C.complexificationOfReal x)) :=
    toMatrix_ad_cartan_weightBasis I c (C.complexificationOfReal x)
  rw [map_mul, hA, complexAdjointMatrixInBasis_boundarylessExponential I c.basis (x : 𝔤),
    hX, Matrix.exp_diagonal, Pi.exp_def, Matrix.diagonal_mul_diagonal]
  simp only [← Complex.exp_eq_exp_ℂ, A]
  rfl

open Classical in
/-- At the index equal to the number of zero weights, the shifted
    characteristic coefficient is the product over the nonzero weights. -/
theorem shiftedAdjointCharpoly_coeff_cartan_exponential
    (a : G) {C : LieSubalgebra ℝ 𝔤} (hC : C ≤ realAdjointFixedSubalgebra I a)
    (hR : CartanRootDecomposition C.complexification)
    (c : CartanWeightBasis C.complexification ι) (x : C) :
    let s := (Finset.univ : Finset ι).filter (fun i => c.weight i = 0)
    ((shiftedAdjointCharpoly I (a * boundarylessExponential (G := G) I (x : 𝔤))).coeff s.card : ℂ) =
      ∏ i ∈ (Finset.univ : Finset ι).filter (fun i => c.weight i ≠ 0),
        (1 - cartanExponentialAdjointEigenvalue I a c x i) := by
  classical
  intro s
  let η : ι → ℂ := cartanExponentialAdjointEigenvalue I a c x
  let q (i : ι) := (X : ℂ[X]) - Polynomial.C (η i - 1)
  have hη (i : ι) (hi : c.weight i = 0) : η i = 1 := by
    change c.fixedAutomorphismEigenvalue (complexAdjointLieEquiv I a) i * Complex.exp _ = 1
    rw [c.fixedAutomorphismEigenvalue_eq_one_of_weight_zero _ hR
      (complexAdjointLieEquiv_eq_self_of_mem_complexification I a hC) hi, hi]
    simp
  have hq : (∏ i ∈ s, q i) = (X : ℂ[X]) ^ s.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [show q i = X - Polynomial.C (η i - 1) from rfl,
      hη i (Finset.mem_filter.mp hi).2, sub_self, map_zero, sub_zero]
  rw [← coeff_charpoly_complexAdjointMatrixInBasis_sub_one I c.basis,
    complexAdjointMatrixInBasis_mul_boundarylessExponential_eq_diagonal I a hC hR c x,
    ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.charpoly_diagonal]
  change (∏ i, q i).coeff s.card = ∏ i ∈ Finset.univ.filter (fun i => c.weight i ≠ 0), (1 - η i)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => c.weight i = 0) q,
    hq, coeff_X_pow_mul']
  simp only [le_rfl, ite_true, Nat.sub_self]
  rw [← constantCoeff_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [q]

end Langlands.Archimedean
