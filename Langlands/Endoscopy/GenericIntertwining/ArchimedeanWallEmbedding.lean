import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallDescent
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDetection

/-! # Compact-picture embeddings from inducing maps -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.InducingMap

open Langlands.RealReductive Langlands.Archimedean Wall Function
open scoped _root_.Topology

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {A : ParabolicPair P.zeroLevi}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {α : A.ComplexDual}
  {δ : HilbertRepresentation.{v,e} (P.refinement A).zeroLeviSubgroup}
  (a : InducingMap σ τ α) (ha : Continuous a.atOne) (hi : Injective a.j)
  (E : τ.Space ≃L[ℂ] δ.Space)
  (hE : ∀ m v, E ((P.refinementCoefficient A τ).action m v) = δ.action m (E v))
  {x y : P.ComplexDual} {r s : (P.refinement A).ComplexDual}
  (hx : P.parabolicRefinementParameter A α x = r)
  (hy : P.parabolicRefinementParameter A α y = s)

include hi in
theorem sectionLift_injective (hc : Continuous[P.smoothInductionTopology σ x, inferInstance]
    (a.read x 1)) : Injective (a.sectionLift hc) := by
  intro F F' h
  apply Subtype.ext
  funext g
  have e := congrArg (ParabolicPair.levelSection τ α x g) h
  rw [a.level, a.level] at e
  exact congrArg Subtype.val (hi e)

/-- Embed the smooth induction in a refinement, identifying the new coefficient
space and parameter with a chosen realization of the refined induction. -/
def picture : PictureEmbedding σ δ x r where
  lift := (transportTarget (δ := P.refinementCoefficient A τ) (δ' := δ) E hE hx).toLinearMap.comp
    (a.sectionLift (a.continuous_read ha x))
  inj := by
    intro F F' h
    apply a.sectionLift_injective hi (a.continuous_read ha x)
    apply Subtype.ext
    funext g
    apply E.injective
    exact congrArg (fun U : (P.refinement A).normalizedInductionSmooth δ r => U.val g) h
  finite F hF := map_mem_kFiniteVectors_of_intertwines_subgroup _ R.maximalCompact
    (fun _ _ => rfl) hF

theorem picture_apply (F : P.normalizedInductionSmooth σ x) (g : G) :
    ((a.picture ha hi E hE hx).lift F).val g = E (a.read x g F) := rfl

theorem picture_flat (F : P.normalizedInductionSmooth σ x) :
    (a.picture ha hi E hE hy).lift (flatTransport σ x y F) =
      flatTransport δ r s ((a.picture ha hi E hE hx).lift F) := by
  apply ext_compact δ s
  intro k
  rw [flatTransport_compact, picture_apply, picture_apply]
  have he : value y k σ (flatTransport σ x y F) = value x k σ F :=
    Subtype.ext (flatTransport_compact σ x y F k)
  exact congrArg (fun v => E ((a.j v).val 1)) he

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.InducingMap
