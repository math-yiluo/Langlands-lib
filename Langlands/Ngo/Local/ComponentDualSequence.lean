import Langlands.Ngo.Local.PicardComponentDual
import Langlands.Ngo.Local.CameralBoundary
import Langlands.GroupScheme.Loop.PicardComponentSequence

/-! # Geometric Picard component sequence with its diagonalizable duals -/

noncomputable section
universe u v r t z
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.IdentityComponent Langlands.Topology
open scoped CategoryTheory.MonObj CategoryTheory.Obj Langlands.GroupScheme.HenselianComponents TensorProduct

namespace Langlands.Ngo.Local
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum Multiplicative

set_option maxHeartbeats 1200000 in
/-- A single choice of geometric presentations, maps and component isomorphism
realizes both the connected model quotient and the dual description. -/
def HasPicardDualSequence {K : Type u} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{v,u,u}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    {C : Type u} [CommRing C] [Algebra (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L)
    (ht : TwistedTorsorStatement.{u})
    {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
    [IsCommMonObj G.X] [Smooth G.X.hom] [IsAffineHom G.X.hom] (d : G ⟶ H)
    (l : (loop (k := CommRingCat.of K) G).obj (CommAlgCat.of K K) →*
      FixedWeil.points ρ (characterAction D.datum)
        (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)))
    (f : FixedWeil.points ρ (characterAction D.datum)
      (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)) →*
        Multiplicative (cocharacterRep D π).Coinvariants) : Prop :=
  let Λ := Multiplicative (cocharacterRep D π).Coinvariants
  let v := f.comp l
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
      RealizesNeutralQuotient ht i d v e ∧
      (∀ x, m x = 1 ↔ coinvariantMap D π (e x).toAdd = 0) ∧
      ∃ j : CentreTorsionEquiv D π K, IsCameralPair D θ π ρ y f j ∧
        (c.comp δ).range.map e.toMonoidHom = (centreToCoinvariants D π j).range ∧
        RealizesPicardDual.{v,u,t,_,_,z} D π j m e

set_option maxHeartbeats 1200000 in
/-- The normalized boundary computation upgrades the geometric component
sequence to one with the two explicit diagonalizable duals. -/
def ComponentDualSequenceStatement : Prop :=
  ∀ {K : Type u} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{v,u,u}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    {C : Type u} [CommRing C] [Algebra (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L)
    (b : C →ₐ[PowerSeries K] integralClosure (PowerSeries K) L),
    letI := discResidue K
    ∀ (s : integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K)
      (hb : ∀ w ∈ π.range, ∀ a, s (b (ρ w a)) = s (b a)),
    CameralCentreFormula D θ π ρ y b s hb →
    let τ := characterAction D.datum
    let F := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)
    let M := (cocharacterRep D π).Coinvariants
    ∀ (f : FixedWeil.points ρ τ F →* Multiplicative M),
    (∀ p, HasCameralClass D θ π (weilGenericEval ρ τ y p) (f p)) →
    ∀ (ht : TwistedTorsorStatement.{u})
      {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
      [IsCommMonObj G.X] [Smooth G.X.hom] [IsAffineHom G.X.hom] (d : G ⟶ H)
      (l : (loop (k := CommRingCat.of K) G).obj (CommAlgCat.of K K) →* FixedWeil.points ρ τ F)
      (sec : (Multiplicative (D.X ⧸ Q D) →* Kˣ) → rationalPoints G),
    Function.Surjective (reductionComponent K G ∘ sec) →
    (∀ ψ, l (sectionLoop G (sec ψ)) = weilCentre D ρ F
      ((Units.map (algebraMap K (LaurentSeries K)).toMonoidHom).comp ψ)) →
    HasPicardComponentSequence (K := K) ht d (f.comp l) →
    HasPicardDualSequence.{u,v,r,t,z} D θ π ρ y ht d l f

end Langlands.Ngo.Local
