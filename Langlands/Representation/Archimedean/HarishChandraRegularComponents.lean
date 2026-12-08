import Langlands.Analysis.ExponentialSubmonoid
import Langlands.Representation.Archimedean.HarishChandraRegularSetHaar
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # The adjoint discriminant on connected components -/

noncomputable section

open MeasureTheory Set
open Langlands.Analysis Langlands.Geometry.Manifold
open scoped ContDiff Manifold Matrix.Norms.Operator Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "𝔅" => Module.Basis.baseChange ℂ (Module.finBasis ℝ 𝔤)
local notation "Mat" => Matrix (Fin (Module.finrank ℝ 𝔤)) (Fin (Module.finrank ℝ 𝔤)) ℂ

/-- The complex adjoint representation in the scalar extension of the real finite basis. -/
def complexAdjointMatrix : G →* Mat :=
  (LinearMap.toMatrixAlgEquiv 𝔅).toMonoidHom.comp
    ((Module.End.baseChangeHom ℝ ℂ 𝔤).toMonoidHom.comp
      (tangentAdjointRepresentation (E := E) (G := G) I))

/-- The complex adjoint Lie algebra action in the same basis as `complexAdjointMatrix`. -/
def complexAdjointLieMatrix : 𝔤ℂ →ₗ[ℂ] Mat :=
  (LinearMap.toMatrixAlgEquiv 𝔅).toLinearMap.comp (LieAlgebra.ad ℂ 𝔤ℂ).toLinearMap

@[simp]
theorem complexAdjointMatrix_apply (g : G) :
    complexAdjointMatrix I g = LinearMap.toMatrix 𝔅 𝔅 (complexGroupAdjoint I g) :=
  rfl

@[simp]
theorem complexAdjointLieMatrix_apply (X : 𝔤ℂ) :
    complexAdjointLieMatrix I X = LinearMap.toMatrix 𝔅 𝔅 (LieAlgebra.ad ℂ 𝔤ℂ X) :=
  rfl

private theorem coeff_charpoly_complexAdjointMatrix_sub_one (g : G) (k : ℕ) :
    ((complexAdjointMatrix I g - 1).charpoly.coeff k) =
      ((shiftedAdjointCharpoly I g).coeff k : ℂ) := by
  have hM : complexAdjointMatrix I g - 1 =
      LinearMap.toMatrix 𝔅 𝔅 (((groupTangentConjugation I g).toLinearMap - 1).baseChange ℂ) := by
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_one, map_sub, LinearMap.toMatrix_one]
    rfl
  rw [hM, LinearMap.charpoly_toMatrix, LinearMap.charpoly_baseChange, Polynomial.coeff_map]
  rfl

private theorem exists_real_imaginary_tmul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : ℂ ⊗[ℝ] V) : ∃ Y Z : V, X = (1 : ℂ) ⊗ₜ[ℝ] Y + Complex.I ⊗ₜ[ℝ] Z := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    refine ⟨z.re • X, z.im • X, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
  | add X X' hX hX' =>
    obtain ⟨Y, Z, rfl⟩ := hX
    obtain ⟨Y', Z', rfl⟩ := hX'
    exact ⟨Y + Y', Z + Z', by simp only [TensorProduct.tmul_add, add_add_add_comm]⟩

private theorem analyticAt_matrix_charpoly_coeff_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (A : Matrix ι ι ℂ) :
    AnalyticAt ℂ (fun M : Matrix ι ι ℂ => (M - 1).charpoly.coeff k) A := by
  let e (i : ι × ι) : Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M i.1 i.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he (i : ι × ι) : AnalyticAt ℂ (fun M : Matrix ι ι ℂ => (M - 1) i.1 i.2) A :=
    (e i).toContinuousLinearMap.analyticAt A |>.sub analyticAt_const
  let entries (M : Matrix ι ι ℂ) (i : ι × ι) := (M - 1) i.1 i.2
  have hpoly (p : MvPolynomial (ι × ι) ℂ) :
      AnalyticAt ℂ (fun M => MvPolynomial.eval (entries M) p) A := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa only [MvPolynomial.eval_C] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : Matrix ι ι ℂ => c) A)
    | add p q hp hq => simpa only [map_add, Pi.add_def] using (hp.add hq)
    | mul_X p i hp =>
      simpa only [map_mul, MvPolynomial.eval_X, entries, Pi.mul_def] using (hp.mul (he i))
  have hcoeff (M : Matrix ι ι ℂ) : (M - 1).charpoly.coeff k =
      MvPolynomial.eval (entries M) ((Matrix.charpoly.univ ℂ ι).coeff k) :=
    (Matrix.charpoly.univ_coeff_eval₂Hom ι (RingHom.id ℂ) (entries M) k).symm
  simp_rw [hcoeff]
  exact hpoly _

/-- Every connected component contains a regular element provided the real adjoint
exponentials occur in the identity component and the complex adjoint action is inner. -/
theorem exists_isHarishChandraRegular_in_connectedComponent
    (hinner : HasInnerComplexAdjoint (G := G) I)
    (hexp : ∀ X : 𝔤, ∃ g ∈ connectedComponent (1 : G),
      complexAdjointMatrix I g =
        NormedSpace.exp (complexAdjointLieMatrix I ((1 : ℂ) ⊗ₜ[ℝ] X)))
    (a : G) : ∃ g ∈ connectedComponent a, IsHarishChandraRegular I g := by
  classical
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let T := complexAdjointLieMatrix I (G := G)
  let S : Submodule ℝ Mat :=
    ((T.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ 𝔤 1)).range
  let A := complexAdjointMatrix I (G := G)
  let A₀ := MonoidHom.mrange (A.comp (Subgroup.connectedComponentOfOne G).subtype)
  have hreal : exponentialSubmonoid (S : Set Mat) ≤ A₀ := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨x, ⟨X, rfl⟩, rfl⟩
    obtain ⟨g, hg, he⟩ := hexp X
    exact ⟨⟨g, hg⟩, he⟩
  let Q : Set Mat := {x | ∃ b ∈ S, ∃ c ∈ S, x = b + Complex.I • c}
  have hcomplex (g : G) : A g ∈ exponentialSubmonoid Q := by
    obtain ⟨xs, hxs⟩ := hinner g
    change A g = (xs.map fun X => NormedSpace.exp (T X)).prod at hxs
    rw [hxs]
    clear hxs
    induction xs with
    | nil => exact one_mem _
    | cons X xs ih =>
      refine mul_mem (Submonoid.subset_closure ⟨T X, ?_, rfl⟩) ih
      obtain ⟨Y, Z, hYZ⟩ := exists_real_imaginary_tmul (V := 𝔤) X
      refine ⟨T ((1 : ℂ) ⊗ₜ[ℝ] Y), ⟨Y, rfl⟩, T ((1 : ℂ) ⊗ₜ[ℝ] Z), ⟨Z, rfl⟩, ?_⟩
      have hZ : Complex.I ⊗ₜ[ℝ] Z = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] Z) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hYZ, hZ, map_add, map_smul]
  have hmin : ∃ n, ∃ g : G, adjointGeneralizedFixedDimension I g = n := ⟨_, 1, rfl⟩
  obtain ⟨b, hb⟩ := Nat.find_spec hmin
  have hbreg : IsHarishChandraRegular I b := by
    intro x
    rw [hb]
    exact Nat.find_min' hmin ⟨x, rfl⟩
  let k := adjointGeneralizedFixedDimension I b
  let f (M : Mat) := ((A a * M - 1).charpoly.coeff k)
  have hf (M : Mat) : AnalyticAt ℂ f M :=
    AnalyticAt.comp (f := fun N : Mat => A a * N)
      (analyticAt_matrix_charpoly_coeff_sub_one k _)
      (analyticAt_const.mul analyticAt_id)
  by_contra! h
  have hzero (M : Mat) (hM : M ∈ exponentialSubmonoid (S : Set Mat)) : f M = 0 := by
    obtain ⟨g, hg⟩ := hreal hM
    have hg₀ : (g : G) ∈ connectedComponent (1 : G) := g.property
    have hag : a * (g : G) ∈ connectedComponent a := by
      have hmem : a * (g : G) ∈ a • connectedComponent (1 : G) := ⟨g, hg₀, rfl⟩
      rwa [smul_connectedComponent, mul_one] at hmem
    have hcoeff : (shiftedAdjointCharpoly I (a * (g : G))).coeff k = 0 := by
      by_contra hc
      exact h _ hag ((shiftedAdjointCharpoly_coeff_ne_zero_iff_of_regular I hbreg _).mp hc)
    change A (g : G) = M at hg
    change (A a * M - 1).charpoly.coeff k = 0
    rw [← hg, ← map_mul, coeff_charpoly_complexAdjointMatrix_sub_one, hcoeff, Complex.ofReal_zero]
  have hz := eq_zero_on_exponentialSubmonoid_complex S hf hzero _ (hcomplex (a⁻¹ * b))
  change ((A a * A (a⁻¹ * b) - 1).charpoly.coeff k) = 0 at hz
  rw [← map_mul, mul_inv_cancel_left, coeff_charpoly_complexAdjointMatrix_sub_one] at hz
  exact ((shiftedAdjointCharpoly_coeff_ne_zero_iff_of_regular I hbreg b).mpr hbreg)
    (Complex.ofReal_eq_zero.mp hz)

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The real adjoint exponential condition gives a Haar-conull regular locus
on a Harish-Chandra class group. -/
theorem measure_zero_not_isHarishChandraRegular_of_real_adjoint_exp
    (hclass : IsHarishChandraClass (G := G) I)
    (hexp : ∀ X : 𝔤, ∃ g ∈ connectedComponent (1 : G),
      complexAdjointMatrix I g =
        NormedSpace.exp (complexAdjointLieMatrix I ((1 : ℂ) ⊗ₜ[ℝ] X)))
    (μ : Measure G) [μ.IsHaarMeasure] : μ {g | ¬ IsHarishChandraRegular I g} = 0 := by
  let _ : Finite (ConnectedComponents G) := hclass.2.1
  exact measure_zero_not_isHarishChandraRegular_of_each_component I μ
    (exists_isHarishChandraRegular_in_connectedComponent I hclass.2.2.1 hexp)

end Langlands.Archimedean
