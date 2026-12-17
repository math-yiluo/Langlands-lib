import Langlands.GroupScheme.Loop.NeutralCosets
import Langlands.AlgebraicGeometry.IndSchemeTopology
import Langlands.Topology.ComponentGroup

/-! # Generic valuations and the integral boundary on Picard components -/

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor IdentityComponent Langlands.Topology
open scoped HenselianComponents

/-- A surjective valuation whose kernel is given by neutral reduction in the
larger model computes the actual Picard components of the neutral source.
On the boundary the formula is evaluation on integral sections. -/
def ComponentValuationStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (ht : TwistedTorsorStatement.{u})
    (G J H N : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj G.X] [IsCommMonObj J.X] [IsCommMonObj H.X] [IsCommMonObj N.X]
    [Smooth G.X.hom] [Smooth J.X.hom] [Smooth H.X.hom] [Smooth N.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom J.X.hom] [IsAffineHom H.X.hom] [IsAffineHom N.X.hom]
    (i : J ⟶ G) (j : N ⟶ H) (f : G ⟶ H),
    IsRelativeIdentityComponent G i → IsRelativeIdentityComponent H j →
    let b := Spec.algebraMap (PowerSeries K) (LaurentSeries K)
    ConnectedSpace ((baseChange b).obj G).X.left → ConnectedSpace ((baseChange b).obj H).X.left →
    IsIso ((baseChange b).map f) →
    ∀ (P : IndSchemePresentation (grassmannian J)) (Q : IndSchemePresentation (grassmannian N))
      (R : IndSchemePresentation (grassmannian H)), Q.FiniteType →
    @DiscreteTopology _ R.geometricTopology →
    let A := CommAlgCat.of (CommRingCat.of K) K
    letI : TopologicalSpace ((Picard.functorOfTwists ht J).obj A) := P.geometricTopology
    letI : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
    let S := (baseChange (Spec.algebraMap (PowerSeries K) K)).obj G
    ∀ {Λ : Type v} [Group Λ] (v : (loop G).obj A →* Λ), Function.Surjective v →
    (∀ x, v x = 1 ↔ ∃ y, targetLoop f x = sectionLoop H y ∧ reductionComponent K H y = 1) →
    (∃! g : J ⟶ N, g ≫ j = i ≫ f) ∧
    ∃ h : SeparatelyContinuousMul ((Picard.functorOfTwists ht J).obj A),
    letI := h
    let c := componentProjection ((Picard.functorOfTwists ht J).obj A)
    ∃! e : ComponentGroup ((Picard.functorOfTwists ht J).obj A) ≃* Λ,
      (∀ x, e (c (picardLoop ht J A x)) = v (targetLoop i x)) ∧
      ∀ δ : RationalComponentQuotient S →* (Picard.functorOfTwists ht J).obj A,
        (∀ y x, targetLoop i x = sectionLoop G y →
          δ (reductionComponent K G y) = picardLoop ht J A x) →
        (∀ y, e (c (δ (reductionComponent K G y))) = v (sectionLoop G y)) ∧
        ∀ t, t ∈ (c.comp δ).range.map e.toMonoidHom ↔ ∃ y, v (sectionLoop G y) = t

end Langlands.GroupScheme.Loop
