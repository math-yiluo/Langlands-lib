import Langlands.GroupScheme.Loop.NeutralCosets
import Langlands.GroupScheme.Loop.PicardExtension
import Langlands.AlgebraicGeometry.IndSchemeTopology
import Langlands.Topology.ComponentGroup

/-! # The component sequence and the connected model quotient -/

noncomputable section
universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor IdentityComponent Langlands.Topology
open scoped HenselianComponents

/-- The component isomorphism factors through extension to the relative identity
component of the target, with open irreducible kernel. -/
def RealizesNeutralQuotient {K : Type u} [Field K] [IsAlgClosed K] (ht : TwistedTorsorStatement.{u})
    {G J H : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
    [IsCommMonObj J.X] [Smooth J.X.hom] [IsAffineHom J.X.hom] (i : J ⟶ G) (f : G ⟶ H)
    {Λ : Type v} [Group Λ] (v : (loop G).obj (CommAlgCat.of (CommRingCat.of K) K) →* Λ)
    [TopologicalSpace ((Picard.functorOfTwists ht J).obj (CommAlgCat.of (CommRingCat.of K) K))]
    [SeparatelyContinuousMul ((Picard.functorOfTwists ht J).obj (CommAlgCat.of (CommRingCat.of K) K))]
    (e : ComponentGroup ((Picard.functorOfTwists ht J).obj (CommAlgCat.of (CommRingCat.of K) K)) ≃* Λ) :
    Prop :=
  ∃ (N : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))) (j : N ⟶ H),
  IsRelativeIdentityComponent H j ∧
  ∃ (_ : IsCommMonObj N.X) (_ : Smooth N.X.hom) (_ : IsAffineHom N.X.hom)
    (Q : IndSchemePresentation (k := CommRingCat.of K) (grassmannian N)), Q.FiniteType ∧
  ∃ g : J ⟶ N, g ≫ j = i ≫ f ∧ (∀ g', g' ≫ j = i ≫ f → g' = g) ∧
  let A := CommAlgCat.of (CommRingCat.of K) K
  let X := (Picard.functorOfTwists ht J).obj A
  let Y := (Picard.functorOfTwists ht N).obj A
  letI : TopologicalSpace Y := Q.geometricTopology
  let q := ((picardExtension ht g).app A).hom
  let Z : Set X := q.ker
  let B := ((sectionLoop N).range.map (targetLoop j)).comap (targetLoop f)
  Function.Bijective (targetLoop f) ∧ Function.Bijective (targetLoop j) ∧
  B = v.ker ∧
  (∃ _ : B.Normal, ∃! d : ((loop G).obj A ⧸ B) ≃* Λ, ∀ x, d (QuotientGroup.mk x) = v x) ∧
  DiscreteTopology Y ∧ Function.Surjective q ∧ IsOpen Z ∧ IsIrreducible Z ∧
    Z = connectedComponent (1 : X) ∧
    ∃! r : Y ≃* Λ, ∀ z, r (q z) = e (componentProjection X z)

/-- A geometric component sequence for the relative identity component of `G`,
with component values on loops and on the entire special-fibre boundary. -/
def HasPicardComponentSequence {K : Type u} [Field K] [IsAlgClosed K] (ht : TwistedTorsorStatement.{u})
    {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
    [IsCommMonObj G.X] [Smooth G.X.hom] [IsAffineHom G.X.hom] (f : G ⟶ H)
    {Λ : Type v} [Group Λ] (v : (loop G).obj (CommAlgCat.of (CommRingCat.of K) K) →* Λ) : Prop :=
  ∃ (J : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))) (i : J ⟶ G),
  IsRelativeIdentityComponent G i ∧
  ∃ (_ : IsCommMonObj J.X) (_ : Smooth J.X.hom) (_ : IsAffineHom J.X.hom)
    (P : IndSchemePresentation (k := CommRingCat.of K) (grassmannian J))
    (U : IndSchemePresentation (k := CommRingCat.of K) (grassmannian G)),
  P.FiniteType ∧ U.FiniteType ∧
  let A := CommAlgCat.of (CommRingCat.of K) K
  let X := (Picard.functorOfTwists ht J).obj A
  let Y := (Picard.functorOfTwists ht G).obj A
  letI : TopologicalSpace X := P.geometricTopology
  letI : TopologicalSpace Y := U.geometricTopology
  letI : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
  let S := (baseChange (Spec.algebraMap (PowerSeries K) K)).obj G
  Finite (RationalComponentQuotient S) ∧ Function.Surjective (reductionComponent K G) ∧
    Function.Bijective (targetLoop i) ∧
    ∃ (_ : SeparatelyContinuousMul X) (_ : SeparatelyContinuousMul Y)
      (δ : RationalComponentQuotient S →* X) (p : X →* Y) (hp : _root_.Topology.IsQuotientMap p),
    (∀ y x, targetLoop i x = sectionLoop G y → δ (reductionComponent K G y) = picardLoop ht J A x) ∧
    (∀ z, p z = (mapGroupOfTwists ht i).app A z) ∧
    Function.Injective δ ∧ δ.range = p.ker ∧ Finite p.ker ∧ Function.Surjective p ∧
    let c := componentProjection X
    let m := componentMap p hp.continuous
    Function.Surjective m ∧ Function.MulExact (c.comp δ) m ∧
    ∃ e : ComponentGroup X ≃* Λ,
      (∀ x, e (c (picardLoop ht J A x)) = v (targetLoop i x)) ∧
      (∀ e' : ComponentGroup X ≃* Λ, (∀ x, e' (c (picardLoop ht J A x)) = v (targetLoop i x)) → e' = e) ∧
      (∀ y, e (c (δ (reductionComponent K G y))) = v (sectionLoop G y)) ∧
      (∀ t, t ∈ (c.comp δ).range.map e.toMonoidHom ↔ ∃ y, v (sectionLoop G y) = t) ∧
      RealizesNeutralQuotient ht i f v e

/-- A quotient of geometric loops detected by neutral reduction in a generically
isomorphic model with discrete Grassmannian gives the geometric component sequence. -/
def PicardComponentSequenceStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (ht : TwistedTorsorStatement.{u})
    (G H : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj G.X] [IsCommMonObj H.X] [Smooth G.X.hom] [Smooth H.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (f : G ⟶ H),
    let b := Spec.algebraMap (PowerSeries K) (LaurentSeries K)
    ConnectedSpace ((baseChange b).obj G).X.left → IsIso ((baseChange b).map f) →
    ∀ (R : IndSchemePresentation (grassmannian H)), @DiscreteTopology _ R.geometricTopology →
    let A := CommAlgCat.of (CommRingCat.of K) K
    letI : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
    ∀ {Λ : Type v} [Group Λ] (v : (loop G).obj A →* Λ), Function.Surjective v →
    (∀ x, v x = 1 ↔ ∃ y, targetLoop f x = sectionLoop H y ∧ reductionComponent K H y = 1) →
    HasPicardComponentSequence ht f v

end Langlands.GroupScheme.Loop
