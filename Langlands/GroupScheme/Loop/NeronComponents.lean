import Langlands.GroupScheme.Loop.NeutralCosets
import Langlands.GroupScheme.Loop.PicardExtension
import Langlands.AlgebraicGeometry.IndSchemeTopology
import Langlands.Topology.ComponentGroup

/-! # Components via the connected Néron model -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor Langlands.Topology

/-- If the affine Grassmannian of the larger model is discrete on geometric points,
so is that of its relative identity component. A generic isomorphism to this
connected model identifies its Picard points with the components of the source. -/
def NeronComponentsStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (ht : TwistedTorsorStatement.{u})
    (J N G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj J.X] [IsCommMonObj N.X] [IsCommMonObj G.X]
    [Smooth J.X.hom] [Smooth N.X.hom] [Smooth G.X.hom]
    [IsAffineHom J.X.hom] [IsAffineHom N.X.hom] [IsAffineHom G.X.hom]
    (i : J ⟶ N) (j : N ⟶ G), IsRelativeIdentityComponent G j →
    ConnectedSpace ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj G).X.left →
    IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map i) →
    ∀ (P : IndSchemePresentation (grassmannian J)) (Q : IndSchemePresentation (grassmannian N))
      (R : IndSchemePresentation (grassmannian G)), Q.FiniteType →
    let A := CommAlgCat.of (CommRingCat.of K) K
    letI : TopologicalSpace ((Picard.functorOfTwists ht J).obj A) := P.geometricTopology
    letI : TopologicalSpace ((Picard.functorOfTwists ht N).obj A) := Q.geometricTopology
    @DiscreteTopology _ R.geometricTopology →
    let p := ((picardExtension ht i).app A).hom
    let Z : Set ((Picard.functorOfTwists ht J).obj A) := p.ker
    DiscreteTopology ((Picard.functorOfTwists ht N).obj A) ∧
    Function.Surjective p ∧ IsOpen Z ∧ IsPreirreducible Z ∧
    Z = connectedComponent (1 : (Picard.functorOfTwists ht J).obj A) ∧
    ∃ h : SeparatelyContinuousMul ((Picard.functorOfTwists ht J).obj A),
    letI := h
    ∃! e : ComponentGroup ((Picard.functorOfTwists ht J).obj A) ≃* (Picard.functorOfTwists ht N).obj A,
      ∀ z, e (componentProjection _ z) = p z

end Langlands.GroupScheme.Loop
