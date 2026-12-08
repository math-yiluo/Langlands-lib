import Langlands.Algebra.ComplexLieExtension
import Langlands.Analysis.ManifoldTestDistribution
import Langlands.Geometry.Manifold.SmoothGroupLieDifferential
import Langlands.Geometry.Manifold.VectorFieldCommutator

/-! # The left regular enveloping action on smooth manifold tests -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Geometry.Manifold Set
open scoped ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

local notation "𝔤" => GroupLieAlgebra I G

/-- The derivative of the left regular action, obtained by transporting the
positive right-orbit derivative through inversion. -/
def leftRegularDirectionalValue (X : 𝔤) (f : G → ℂ) (g : G) : ℂ :=
  groupDirectionalValue I X (f ∘ Inv.inv) g⁻¹

omit [LieGroup I ∞ G] in
theorem leftRegularDirectionalValue_eq (X : 𝔤) (f : G → ℂ) (g : G) :
    leftRegularDirectionalValue I X f g = mfderiv I 𝓘(ℝ, ℂ) (fun y => f (y⁻¹ * g)) 1 X := by
  have heq : (fun y : G => (f ∘ Inv.inv) (g⁻¹ * y)) = fun y : G => f (y⁻¹ * g) := by
    funext y
    simp only [comp_apply, mul_inv_rev, inv_inv]
  rw [leftRegularDirectionalValue, groupDirectionalValue, heq]
  rfl

theorem contMDiff_leftRegularDirectionalValue (X : 𝔤) {f : G → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (leftRegularDirectionalValue I X f) :=
  (contMDiff_groupDirectionalValue I X (hf.comp (contMDiff_inv I ∞))).comp (contMDiff_inv I ∞)

theorem tsupport_leftRegularDirectionalValue_subset (X : 𝔤) (f : G → ℂ) :
    tsupport (leftRegularDirectionalValue I X f) ⊆ tsupport f := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  apply closure_minimal _ (isClosed_tsupport f)
  intro g hg
  by_contra hn
  have h : (fun y : G => f (y⁻¹ * g)) =ᶠ[𝓝 1] fun _ => 0 := by
    have hcont : Continuous (fun y : G => y⁻¹ * g) := continuous_inv.mul continuous_const
    have ht : Tendsto (fun y : G => y⁻¹ * g) (𝓝 1) (𝓝 g) := by
      simpa only [inv_one, one_mul] using hcont.tendsto 1
    have hng : ∀ᶠ y in 𝓝 g, y ∈ (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl.mem_nhds hn
    exact (ht.eventually hng).mono (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  apply hg
  rw [leftRegularDirectionalValue_eq, h.mfderiv_eq, mfderiv_const]
  rfl

/-- A real Lie algebra direction differentiates manifold tests in the left
regular action, preserving smoothness and compact support. -/
def leftRegularTestDerivative (X : 𝔤) : ManifoldTestFunction I G →ₗ[ℂ] ManifoldTestFunction I G where
  toFun f := ⟨leftRegularDirectionalValue I X f, contMDiff_leftRegularDirectionalValue I X f.contMDiff,
    f.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_leftRegularDirectionalValue_subset I X f)⟩
  map_add' f q := Subtype.ext (funext fun g =>
    groupDirectionalValue_add I X (f.contMDiff.comp (contMDiff_inv I ∞))
      (q.contMDiff.comp (contMDiff_inv I ∞)) g⁻¹)
  map_smul' c f := Subtype.ext (funext fun g =>
    groupDirectionalValue_const_smul I X c (f.contMDiff.comp (contMDiff_inv I ∞)) g⁻¹)

@[simp]
theorem leftRegularTestDerivative_apply (X : 𝔤) (f : ManifoldTestFunction I G) (g : G) :
    (leftRegularTestDerivative I X f : G → ℂ) g = leftRegularDirectionalValue I X f g := rfl

variable [CompleteSpace E] [I.Boundaryless] [LieGroup I (minSmoothness ℝ 3) G]

/-- The differential of the left regular action is a Lie algebra action on tests. -/
def leftRegularTestLieAction : 𝔤 →ₗ⁅ℝ⁆ Module.End ℂ (ManifoldTestFunction I G) where
  toFun := leftRegularTestDerivative I
  map_add' X Y := LinearMap.ext fun f => Subtype.ext (funext fun g =>
    groupDirectionalValue_add_direction I X Y ((f : G → ℂ) ∘ Inv.inv) g⁻¹)
  map_smul' c X := LinearMap.ext fun f => Subtype.ext (funext fun g =>
    groupDirectionalValue_smul_direction I c X ((f : G → ℂ) ∘ Inv.inv) g⁻¹)
  map_lie' := by
    intro X Y
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    rw [LieRing.of_associative_ring_bracket]
    change leftRegularDirectionalValue I ⁅X, Y⁆ f g =
      leftRegularDirectionalValue I X (leftRegularDirectionalValue I Y f) g -
        leftRegularDirectionalValue I Y (leftRegularDirectionalValue I X f) g
    simp only [leftRegularDirectionalValue, comp_def, inv_inv]
    exact groupDirectionalValue_commutator_of_vectorFieldCommutator I
      (smoothVectorFieldCommutator_proof (I := I) (M := G)) X Y
      (f.contMDiff.comp (contMDiff_inv I ∞)) g⁻¹

/-- The induced complex enveloping algebra action on manifold tests. -/
def leftRegularTestEnvelopingAction :
    UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] 𝔤) →ₐ[ℂ] Module.End ℂ (ManifoldTestFunction I G) :=
  Langlands.Algebra.ComplexLieExtension.enveloping (leftRegularTestLieAction (G := G) I)

theorem leftRegularTestEnvelopingAction_ι_tmul (c : ℂ) (X : 𝔤) (f : ManifoldTestFunction I G) :
    leftRegularTestEnvelopingAction I (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) f =
      c • leftRegularTestDerivative I X f := by
  unfold leftRegularTestEnvelopingAction
  rw [Langlands.Algebra.ComplexLieExtension.enveloping_generator,
    Langlands.Algebra.ComplexLieExtension.lie_tmul]
  rfl

end Langlands.Archimedean
