import Langlands.Ngo.Local.CameralTransport
import Langlands.GroupScheme.Loop.NeutralComponents

/-! # Cameral coordinates of the map into the auxiliary Picard group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.Topology

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Multiplicative

universe u v t r

/-- For compatible generic torus coordinates, the geometric component map into
the auxiliary group is the map of inertia coinvariants in cameral coordinates. -/
def AuxiliaryComponentMapStatement : Prop :=
  ∀ {K : Type v} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{u,v,v}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup),
    (∃ (c : Coordinates K L) (ζ : Kˣ) (g : I),
      IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L) ∧ IsGenerator c ζ (θ g)) →
    ∀ (ht : TwistedTorsorStatement.{v})
      (N G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
      [IsCommMonObj N.X] [IsCommMonObj G.X] [Smooth N.X.hom] [Smooth G.X.hom]
      [IsAffineHom N.X.hom] [IsAffineHom G.X.hom] (i : N ⟶ G)
      (P : IndSchemePresentation (grassmannian N)) (Q' : IndSchemePresentation (grassmannian G)),
    let A := CommAlgCat.of (CommRingCat.of K) K
    let Z := (Picard.functorOfTwists ht N).obj A
    let Y := (Picard.functorOfTwists ht G).obj A
    letI : TopologicalSpace Z := P.geometricTopology
    letI : TopologicalSpace Y := Q'.geometricTopology
    ∀ [SeparatelyContinuousMul Z] [SeparatelyContinuousMul Y] (p : Z →* Y) (hp : Continuous p),
    (∀ z, p z = (mapGroupOfTwists ht i).app A z) →
    ∀ (b : (loop N).obj A → (Multiplicative D.X →* Lˣ))
      (b₁ : (loop G).obj A → (Multiplicative (auxiliary D).X →* Lˣ))
      (e : ComponentGroup Z ≃* Multiplicative (cocharacterRep D π).Coinvariants)
      (e₁ : ComponentGroup Y ≃*
        Multiplicative (cocharacterRep (auxiliary D) (auxiliaryWeyl D π)).Coinvariants),
    (∀ x, b₁ (targetLoop i x) = (b x).comp (Endoscopy.ConnectedCentreDatum.restrict D).toAddMonoidHom.toMultiplicative) →
    (∀ x, HasCameralClass D θ π (b x) (e (componentProjection Z (picardLoop ht N A x)))) →
    (∀ x, HasCameralClass (auxiliary D) θ (auxiliaryWeyl D π) (b₁ x)
      (e₁ (componentProjection Y (picardLoop ht G A x)))) →
    (∀ z, e₁ (componentMap p hp z) = ofAdd (coinvariantMap D π (e z).toAdd)) ∧
    (∀ y, y ∈ (componentMap p hp).range ↔ (e₁ y).toAdd ∈ Set.range (coinvariantMap D π))

end Langlands.Ngo.Local
