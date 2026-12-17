import Langlands.GroupScheme.Loop.NeutralCosets
import Langlands.GroupScheme.Loop.GeometricCosets

/-! # The component sequence for the relative identity component -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor IdentityComponent Langlands.Topology
open scoped HenselianComponents

/-- Multiplication of geometric Picard points is continuous in each argument. -/
def PicardTranslationsStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (ht : TwistedTorsorStatement.{u})
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj G.X] [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (P : IndSchemePresentation (grassmannian G)),
    let A := CommAlgCat.of (CommRingCat.of K) K
    letI : TopologicalSpace ((Picard.functorOfTwists ht G).obj A) := P.geometricTopology
    SeparatelyContinuousMul ((Picard.functorOfTwists ht G).obj A)

/-- Exact sequences on geometric points and components induced by the inclusion
of the relative identity component. The first arrow on components need not be injective. -/
def NeutralComponentsStatement : Prop :=
  PicardTranslationsStatement.{u} ∧
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (ht : TwistedTorsorStatement.{u})
    (G H : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj G.X] [IsCommMonObj H.X] [Smooth G.X.hom] [Smooth H.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (i : H ⟶ G), IsRelativeIdentityComponent G i →
    ConnectedSpace ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj G).X.left →
    ∀ (P : IndSchemePresentation (grassmannian H)) (Q : IndSchemePresentation (grassmannian G)),
    P.FiniteType →
    let A := CommAlgCat.of (CommRingCat.of K) K
    letI : TopologicalSpace ((Picard.functorOfTwists ht H).obj A) := P.geometricTopology
    letI : TopologicalSpace ((Picard.functorOfTwists ht G).obj A) := Q.geometricTopology
    letI : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
    let S := (baseChange (Spec.algebraMap (PowerSeries K) K)).obj G
    Finite (RationalComponentQuotient S) ∧
    Function.Surjective (reductionComponent K G) ∧
    Function.Bijective (targetLoop i) ∧
    ∃ δ : RationalComponentQuotient S →* (Picard.functorOfTwists ht H).obj A,
    ∃ p : (Picard.functorOfTwists ht H).obj A →* (Picard.functorOfTwists ht G).obj A,
      (∀ y x, targetLoop i x = sectionLoop G y →
        δ (reductionComponent K G y) = picardLoop ht H A x) ∧
      (∀ z, p z = (mapGroupOfTwists ht i).app A z) ∧
      Function.Injective δ ∧ δ.range = p.ker ∧
      ∃ hp : _root_.Topology.IsQuotientMap p,
      ∀ [SeparatelyContinuousMul ((Picard.functorOfTwists ht H).obj A)]
        [SeparatelyContinuousMul ((Picard.functorOfTwists ht G).obj A)],
        Function.Surjective (componentMap p hp.continuous) ∧
        Function.MulExact ((componentProjection _).comp δ) (componentMap p hp.continuous)

end Langlands.GroupScheme.Loop
