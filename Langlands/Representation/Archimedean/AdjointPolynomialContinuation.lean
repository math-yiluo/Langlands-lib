import Langlands.Representation.Archimedean.HarishChandraAdjointExponential
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Continuation of polynomial identities in the adjoint action -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Geometry.Manifold MeasureTheory Set
open scoped ContDiff Manifold Matrix.Norms.Operator Pointwise TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

universe uE uH uG

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type uG} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "ι" => Fin (Module.finrank ℝ 𝔤)
local notation "𝔟" => Module.finBasis ℝ 𝔤

/-- The real adjoint representation in the basis used to define
the complex adjoint matrix after base change. -/
def realAdjointMatrix : G →* Matrix ι ι ℝ :=
  (LinearMap.toMatrixAlgEquiv 𝔟).toMonoidHom.comp
    (tangentAdjointRepresentation (E := E) (G := G) I)

theorem complexAdjointMatrix_eq_map_realAdjointMatrix (g : G) :
    complexAdjointMatrix I g = (realAdjointMatrix I g).map (algebraMap ℝ ℂ) := by
  have hb : (𝔟).baseChange ℂ = Algebra.TensorProduct.basis ℂ 𝔟 := by
    apply DFunLike.ext
    intro i
    rw [Module.Basis.baseChange_apply, Algebra.TensorProduct.basis_apply]
  rw [complexAdjointMatrix_apply, hb]
  exact LinearMap.toMatrix_baseChange ℂ ((groupTangentConjugation I g).toLinearMap) 𝔟 𝔟

private theorem isFiniteDimensionalCoefficient_eval_realAdjointMatrix
    (p : MvPolynomial (ι × ι) ℝ) :
    IsFiniteDimensionalCoefficient.{uE} (fun g : G ↦
      p.eval (fun ij ↦ realAdjointMatrix I g ij.1 ij.2)) := by
  apply isFiniteDimensionalCoefficient_eval
  intro ij
  have hr (g : G) :
      realAdjointMatrix I g ij.1 ij.2 =
        (𝔟).coord ij.1 (tangentAdjointRepresentation (E := E) I g (𝔟 ij.2)) :=
    LinearMap.toMatrix_apply _ _ _ _ _
  simp_rw [hr]
  exact isFiniteDimensionalCoefficient_coefficient
    (tangentAdjointRepresentation (E := E) (G := G) I) (𝔟 ij.2) ((𝔟).coord ij.1)

private theorem continuous_eval_realAdjointMatrix (p : MvPolynomial (ι × ι) ℝ) :
    Continuous (fun g : G ↦ p.eval (fun ij ↦ realAdjointMatrix I g ij.1 ij.2)) := by
  apply p.continuous_eval.comp
  apply continuous_pi
  intro ij
  change Continuous (fun g : G ↦
    LinearMap.toMatrix 𝔟 𝔟 ((groupTangentConjugation I g).toLinearMap) ij.1 ij.2)
  simp only [LinearMap.toMatrix_apply]
  let l : E →ₗ[ℝ] ℝ := (𝔟).coord ij.1
  let v : E := 𝔟 ij.2
  have h : Continuous (fun g : G ↦ (groupTangentConjugation I g : E →L[ℝ] E)) :=
    continuous_tangentConjugation (G := G) I
  have hv : Continuous (fun g : G ↦ (groupTangentConjugation I g : E →L[ℝ] E) v) :=
    Continuous.clm_apply (E := E) (F := E) h (continuous_const (y := v))
  exact l.continuous_of_finiteDimensional.comp hv

private theorem analyticAt_eval_complexMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (p : MvPolynomial (n × n) ℝ) (M : Matrix n n ℂ) :
    AnalyticAt ℂ (fun N : Matrix n n ℂ ↦
      p.eval₂ (algebraMap ℝ ℂ) (fun ij ↦ N ij.1 ij.2)) M := by
  have he (ij : n × n) : AnalyticAt ℂ (fun N : Matrix n n ℂ ↦ N ij.1 ij.2) M :=
    ((Matrix.entryLinearMap ℂ ℂ ij.1 ij.2).toContinuousLinearMap).analyticAt M
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval₂_C] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : Matrix n n ℂ ↦ algebraMap ℝ ℂ c) M)
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add, Pi.add_def] using hp.add hq
  | mul_X p ij hp =>
    simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Pi.mul_def] using hp.mul (he ij)

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
private theorem exists_real_imaginary_adjointTensor (x : 𝔤ℂ) :
    ∃ y z : 𝔤, x = (1 : ℂ) ⊗ₜ[ℝ] y + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] z) := by
  induction x using TensorProduct.inductionOn with
  | tmul c x =>
    refine ⟨c.re • x, c.im • x, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
      ← TensorProduct.add_tmul]
    congr 1
    simpa only [Complex.real_smul, mul_one, smul_eq_mul, mul_comm Complex.I] using
      (Complex.re_add_im c).symm
  | add x x' h h' =>
    obtain ⟨y, z, rfl⟩ := h
    obtain ⟨y', z', rfl⟩ := h'
    exact ⟨y + y', z + z', by simp only [TensorProduct.tmul_add, smul_add, add_add_add_comm]⟩

variable [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- A polynomial identity in the entries of the real adjoint matrix which
holds near one point holds on the whole group if the complex adjoint action
is inner. -/
theorem eval_realAdjointMatrix_eq_zero_of_eventuallyEq
    (hinner : HasInnerComplexAdjoint (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    (p : MvPolynomial (ι × ι) ℝ) {a : G}
    (hzero : ∀ᶠ g in 𝓝 a, p.eval (fun ij ↦ realAdjointMatrix I g ij.1 ij.2) = 0)
    (g : G) : p.eval (fun ij ↦ realAdjointMatrix I g ij.1 ij.2) = 0 := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace H G
  let F (g : G) := p.eval (fun ij ↦ realAdjointMatrix I g ij.1 ij.2)
  let Z : Set G := {g | g ∈ connectedComponent a ∧ F g = 0}
  have hZ : Z ∈ 𝓝 a := inter_mem
    (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := a))) hzero
  obtain ⟨U, hUZ, hU, haU⟩ := mem_nhds_iff.mp hZ
  have hpos : 0 < μ Z := (hU.measure_pos μ ⟨a, haU⟩).trans_le (measure_mono hUZ)
  have hcomp (b : G) (hb : b ∈ connectedComponent a) : F b = 0 := by
    by_contra hb'
    have hp := isFiniteDimensionalCoefficient_eval_realAdjointMatrix (G := G) I p
    have h := hp.measure_zero_on_connectedComponent
      (continuous_eval_realAdjointMatrix (G := G) I p) μ hb hb'
    exact hpos.ne' h
  let A := complexAdjointMatrix (G := G) I
  let T := complexAdjointLieMatrix (G := G) I
  let S := ((T.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ 𝔤 1)).range
  let Q : Set (Matrix ι ι ℂ) := {x | ∃ b ∈ S, ∃ c ∈ S, x = b + Complex.I • c}
  let A₀ := MonoidHom.mrange (A.comp (Subgroup.connectedComponentOfOne G).subtype)
  have hreal : exponentialSubmonoid (S : Set (Matrix ι ι ℂ)) ≤ A₀ := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨x, ⟨X, rfl⟩, rfl⟩
    obtain ⟨b, hb, he⟩ := exists_complexAdjointMatrix_eq_exp I X
    exact ⟨⟨b, hb⟩, he⟩
  have hcomplex (b : G) : A b ∈ exponentialSubmonoid Q := by
    obtain ⟨xs, hxs⟩ := hinner b
    change A b = (xs.map fun X ↦ NormedSpace.exp (T X)).prod at hxs
    rw [hxs]
    clear hxs
    induction xs with
    | nil => exact one_mem _
    | cons X xs ih =>
      refine mul_mem (Submonoid.subset_closure ⟨T X, ?_, rfl⟩) ih
      obtain ⟨y, z, h⟩ := exists_real_imaginary_adjointTensor I X
      refine ⟨T ((1 : ℂ) ⊗ₜ[ℝ] y), ⟨y, rfl⟩, T ((1 : ℂ) ⊗ₜ[ℝ] z), ⟨z, rfl⟩, ?_⟩
      exact (congrArg T h).trans (by rw [map_add, map_smul])
  let P (M : Matrix ι ι ℂ) := p.eval₂ (algebraMap ℝ ℂ) (fun ij ↦ M ij.1 ij.2)
  have hP (b : G) : P (A b) = algebraMap ℝ ℂ (F b) := by
    rw [show A b = (realAdjointMatrix I b).map (algebraMap ℝ ℂ) from
      complexAdjointMatrix_eq_map_realAdjointMatrix I b]
    exact (p.hom_eval₂ (RingHom.id ℝ) (algebraMap ℝ ℂ)
      (fun ij ↦ realAdjointMatrix I b ij.1 ij.2)).symm
  let P₀ (M : Matrix ι ι ℂ) := P (A a * M)
  have hP₀ (M : Matrix ι ι ℂ) : AnalyticAt ℂ P₀ M :=
    AnalyticAt.comp (f := fun N : Matrix ι ι ℂ ↦ A a * N)
      (analyticAt_eval_complexMatrix p _) (analyticAt_const.mul analyticAt_id)
  have hrealZero (M : Matrix ι ι ℂ) (hM : M ∈ exponentialSubmonoid (S : Set _)) :
      P₀ M = 0 := by
    obtain ⟨b, hb⟩ := hreal hM
    have hab : a * (b : G) ∈ connectedComponent a := by
      have h : a * (b : G) ∈ a • connectedComponent (1 : G) := ⟨b, b.property, rfl⟩
      rwa [smul_connectedComponent, mul_one] at h
    change A (b : G) = M at hb
    change P (A a * M) = 0
    rw [← hb, ← map_mul, hP, hcomp _ hab, map_zero]
  have hz := eq_zero_on_exponentialSubmonoid_complex S hP₀ hrealZero _ (hcomplex (a⁻¹ * g))
  change P (A a * A (a⁻¹ * g)) = 0 at hz
  rw [← map_mul, mul_inv_cancel_left, hP] at hz
  exact (algebraMap ℝ ℂ).injective (hz.trans (map_zero _).symm)

end Langlands.Archimedean
