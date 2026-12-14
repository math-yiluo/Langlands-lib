import Langlands.Global.FiniteAdeleGenericCoprime
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Instances.Matrix

/-! # Generic sections from two independent scalar directions -/
noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure NumberField Module
open scoped Classical RestrictedProduct
namespace Langlands.Global.FiniteAdeles

section
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Y" => (ι → R)

/-- The adjugate acting on coordinate vectors. -/
def coordinateAdjugate (f : Module.End R Y) : Module.End R Y :=
  Matrix.toLin' (LinearMap.toMatrix' f).adjugate

theorem apply_coordinateAdjugate (f : Module.End R Y) (y : Y) :
    f (coordinateAdjugate f y) = f.det • y := by
  have h := Matrix.toLin'_mul_apply (LinearMap.toMatrix' f) (LinearMap.toMatrix' f).adjugate y
  rw [Matrix.mul_adjugate, map_smul, Matrix.toLin'_one, Matrix.toLin'_toMatrix',
    LinearMap.det_toMatrix',LinearMap.smul_apply,LinearMap.id_apply] at h
  exact h.symm

variable {D : Type*} [AddCommGroup D] [Module R D]

/-- A Bézout identity for the determinants of two square restrictions
gives a right inverse of the original map. -/
theorem exists_section_of_det_isCoprime (L : D →ₗ[R] Y) (u w : Y →ₗ[R] D)
    (h : IsCoprime (L.comp u).det (L.comp w).det) :
    ∃ S : Y →ₗ[R] D, ∀ y, L (S y) = y := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨a • (u.comp (coordinateAdjugate (L.comp u))) +
    b • (w.comp (coordinateAdjugate (L.comp w))), fun y => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, LinearMap.comp_apply]
  change a • (L.comp u) (coordinateAdjugate (L.comp u) y) +
    b • (L.comp w) (coordinateAdjugate (L.comp w) y) = y
  rw [apply_coordinateAdjugate,apply_coordinateAdjugate,smul_smul,smul_smul,← add_smul,hab,one_smul]

end

section
variable {R E M : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsModuleTopology R E]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

theorem continuous_det_linear (F : E →ₗ[R] Module.End R M) :
    Continuous fun x => (F x).det := by
  let b := Module.Free.chooseBasis R M
  simp_rw [← LinearMap.det_toMatrix b]
  apply Continuous.matrix_det
  exact IsModuleTopology.continuous_of_linearMap ((LinearMap.toMatrix b b).toLinearMap.comp F)

end

local notation "A" => FiniteAdeles ℚ
local notation "Z" => integralFiniteAdeles ℚ
private local instance : SecondCountableTopology A := finiteAdeles_secondCountableTopology ℚ
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : SecondCountableTopology Z :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
private local instance : MeasurableSpace Z := borel Z
private local instance : BorelSpace Z := ⟨rfl⟩

variable {E M : Type*} [AddCommGroup E] [Module A E] [TopologicalSpace E]
    [IsModuleTopology A E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [ContinuousAdd E] [ContinuousSMul A E]
    (μ : Measure E) [μ.IsAddLeftInvariant] [SFinite μ]

/-- Determinants of two linear families are generically coprime if each
can be shifted by scalar endomorphisms while keeping the other fixed. -/
theorem ae_isCoprime_det [AddCommGroup M] [Module A M] [Module.Free A M] [Module.Finite A M]
    (F G : E →ₗ[A] Module.End A M) (u w : E)
    (hu : F u = 1) (hw : G w = 1) (hu' : G u = 0) (hw' : F w = 0) :
    ∀ᵐ x ∂μ, IsCoprime (F x).det (G x).det := by
  let L := fun z : Z × Z => z.1.val • u + z.2.val • w
  have hc : Continuous L := (continuous_subtype_val.comp continuous_fst |>.smul continuous_const).add
    (continuous_subtype_val.comp continuous_snd |>.smul continuous_const)
  apply ae_isCoprime_of_shifts μ _ _ (continuous_det_linear F).measurable
    (continuous_det_linear G).measurable L hc.measurable
  intro x
  refine ⟨(-F x).charpoly,(-G x).charpoly,LinearMap.charpoly_monic _,
    LinearMap.charpoly_monic _, fun z => ?_⟩
  simp [L,map_add,map_smul,hu,hw,hu',hw',LinearMap.eval_charpoly,Algebra.algebraMap_eq_smul_one]

variable {D ι : Type*} [AddCommGroup D] [Module A D] [Fintype ι]
local notation "Y" => (ι → A)

/-- In a bilinear family, two complementary identity restrictions suffice
for almost sure existence of a linear section. -/
theorem ae_exists_section (L : E →ₗ[A] D →ₗ[A] Y) (u w : E) (p q : Y →ₗ[A] D)
    (hp : ∀ y, L u (p y) = y) (hq : ∀ y, L w (q y) = y)
    (hp' : ∀ y, L w (p y) = 0) (hq' : ∀ y, L u (q y) = 0) :
    ∀ᵐ x ∂μ, ∃ S : Y →ₗ[A] D, ∀ y, L x (S y) = y := by
  let F : (Y →ₗ[A] D) → E →ₗ[A] Module.End A Y := fun j =>
    { toFun := fun x => (L x).comp j
      map_add' := by intros; rw [map_add,LinearMap.add_comp]
      map_smul' := by intros; rw [map_smul,LinearMap.smul_comp]; rfl }
  have h := ae_isCoprime_det μ (F p) (F q) u w (LinearMap.ext hp) (LinearMap.ext hq)
    (LinearMap.ext hq') (LinearMap.ext hp')
  exact h.mono fun x hx => exists_section_of_det_isCoprime (L x) p q hx

end Langlands.Global.FiniteAdeles
