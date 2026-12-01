import Langlands.GroupScheme.RelativeIdentityComponent

/-! # The relative identity component for geometrically connected fibres -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- A group scheme with geometrically connected fibres represents its own
relative identity component, on every test scheme. -/
theorem isRelativeIdentityComponent_id_of_geometricallyConnected
    {S : Scheme.{u}} (H : GroupScheme S) [GeometricallyConnected H.X.hom] :
    IsRelativeIdentityComponent H (𝟙 H) := by
  refine ⟨?_, fun T x => ?_⟩
  · change IsOpenImmersion (𝟙 H.X.left)
    infer_instance
  · constructor
    · intro _ s
      let : ConnectedSpace (RelativeIdentityComponent.residueFiber H s).X.left :=
        inferInstanceAs (ConnectedSpace (H.X.hom.fiber s))
      change Set.range (RelativeIdentityComponent.residueFiberPoint H x s).left ⊆
        connectedComponent _
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.subset_univ _
    · intro _
      exact ⟨x, Category.comp_id x⟩

end Langlands.GroupScheme
