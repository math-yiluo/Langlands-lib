import Langlands.Ngo.Local.CameralTransport
import Langlands.GroupScheme.Loop.TorusQuotientComponents

/-! # Identification of auxiliary Picard components from the two neutral quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.IdentityComponent Langlands.Topology

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Multiplicative

universe u v t r s l

/-- A component quotient on inertia coinvariants, computed by evaluating loops
in a specified cameral coordinate system. -/
def RealizesCameralComponents {K : Type v} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{u,v,v}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    {B : Type s} [Group B] {Z : Type l} [Group Z]
    (c : B →* Z) (b : B → (Multiplicative D.X →* Lˣ))
    (q : Multiplicative (cocharacterRep D π).Coinvariants →* Z) : Prop :=
  Function.Surjective q ∧ Finite q.ker ∧
  ∃ v : B →* Multiplicative (cocharacterRep D π).Coinvariants,
    Function.Surjective v ∧ ∀ x, HasCameralClass D θ π (b x) (v x) ∧ q (v x) = c x

/-- The full auxiliary component group, its embedding of the original group
and the common image with the relative identity component. -/
def RealizesAuxiliaryImage {K : Type v} [Field K] [IsAlgClosed K]
    (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] (π : I →* D.datum.weylGroup)
    (ht : TwistedTorsorStatement.{v})
    {H G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
    [IsCommMonObj H.X] [IsCommMonObj G.X] [Smooth H.X.hom] [Smooth G.X.hom]
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] (i : H ⟶ G)
    (P : IndSchemePresentation (grassmannian H)) (U : IndSchemePresentation (grassmannian G)) :
    let A := CommAlgCat.of (CommRingCat.of K) K
    let X := (Picard.functorOfTwists ht H).obj A
    let Y := (Picard.functorOfTwists ht G).obj A
    letI : TopologicalSpace X := P.geometricTopology
    letI : TopologicalSpace Y := U.geometricTopology
    ∀ [SeparatelyContinuousMul X] [SeparatelyContinuousMul Y],
      (Multiplicative (cocharacterRep D π).Coinvariants →* ComponentGroup X) →
      (Multiplicative (cocharacterRep (auxiliary D) (auxiliaryWeyl D π)).Coinvariants →*
        ComponentGroup Y) → Prop := by
  intro A X Y
  letI : TopologicalSpace X := P.geometricTopology
  letI : TopologicalSpace Y := U.geometricTopology
  intro _ _ q q₁
  exact Function.Bijective q₁ ∧
    ∃ f : X →* Y, (∀ z, f z = (mapGroupOfTwists ht i).app A z) ∧
      IsOpen (Set.range f) ∧ ∃ hf : _root_.Topology.IsClosedEmbedding f,
      Function.Injective (componentMap f hf.continuous) ∧
      (∀ m, componentMap f hf.continuous (q m) = q₁ (ofAdd (coinvariantMap D π m.toAdd))) ∧
      (∀ m, q₁ m ∈ (componentMap f hf.continuous).range ↔ m.toAdd ∈ Set.range (coinvariantMap D π)) ∧
      ∀ (N : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
        [IsCommMonObj N.X] [Smooth N.X.hom] [IsAffineHom N.X.hom] (j : N ⟶ H),
        IsRelativeIdentityComponent H j →
        ∀ (R : IndSchemePresentation (grassmannian N)), R.FiniteType →
        let Z := (Picard.functorOfTwists ht N).obj A
        letI : TopologicalSpace Z := R.geometricTopology
        ∃ g : Z →* Y, (∀ z, g z = (mapGroupOfTwists ht (j ≫ i)).app A z) ∧
          ∃ hg : Continuous g, ∀ [SeparatelyContinuousMul Z],
            (componentMap f hf.continuous).range = (componentMap g hg).range

/-- With the boundary kernel known for the original group, the auxiliary
component quotient is an isomorphism and the embedded image is explicit. -/
def AuxiliaryPicardComparisonStatement : Prop :=
  ∀ {K : Type v} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{u,v,v}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup),
    (∃ (c : Coordinates K L) (ζ : Kˣ) (g : I),
      IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L) ∧ IsGenerator c ζ (θ g)) →
    ∀ (ht : TwistedTorsorStatement.{v})
      (H G C : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
      [IsCommMonObj H.X] [IsCommMonObj G.X] [IsCommMonObj C.X]
      [Smooth H.X.hom] [Smooth G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
      (i : H ⟶ G) [Mono i.hom.hom] (p : G ⟶ C),
    RelativeTorus.IsTorus C → Smooth p.hom.hom.left → Surjective p.hom.hom.left →
    (∀ (T : Over (Spec (CommRingCat.of (PowerSeries K)))) (g : T ⟶ G.X),
      g ≫ p.hom.hom = 1 ↔ g ∈ (SubgroupFunctor.range i).carrier T) →
    ConnectedSpace ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj H).X.left →
    ∀ (P : IndSchemePresentation (grassmannian H)) (U : IndSchemePresentation (grassmannian G)),
    let A := CommAlgCat.of (CommRingCat.of K) K
    let X := (Picard.functorOfTwists ht H).obj A
    let Y := (Picard.functorOfTwists ht G).obj A
    letI : TopologicalSpace X := P.geometricTopology
    letI : TopologicalSpace Y := U.geometricTopology
    ∀ [SeparatelyContinuousMul X] [SeparatelyContinuousMul Y]
      (b : (loop H).obj A → (Multiplicative D.X →* Lˣ))
      (b₁ : (loop G).obj A → (Multiplicative (auxiliary D).X →* Lˣ))
      (q : Multiplicative (cocharacterRep D π).Coinvariants →* ComponentGroup X)
      (q₁ : Multiplicative (cocharacterRep (auxiliary D) (auxiliaryWeyl D π)).Coinvariants →*
        ComponentGroup Y),
    (∀ x, b₁ (targetLoop i x) = (b x).comp
      (Endoscopy.ConnectedCentreDatum.restrict D).toAddMonoidHom.toMultiplicative) →
    RealizesCameralComponents D θ π ((componentProjection X).comp (picardLoop ht H A)) b q →
    RealizesCameralComponents (auxiliary D) θ (auxiliaryWeyl D π)
      ((componentProjection Y).comp (picardLoop ht G A)) b₁ q₁ →
    (∀ m, q m = 1 → coinvariantMap D π m.toAdd = 0) →
    RealizesAuxiliaryImage D π ht i P U q q₁

end Langlands.Ngo.Local
