import Langlands.Ngo.Local.ComponentDualSequence

/-! # The full Picard component quotient on cameral classes -/

noncomputable section
universe u v r t z
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.IdentityComponent Langlands.Topology
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct

namespace Langlands.Ngo.Local
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum Multiplicative

/-- A finite-kernel component quotient on the full local Picard group,
computed by a surjective loop class map with given boundary classes. -/
def HasLoopComponentQuotient {K : Type u} [Field K] [IsAlgClosed K]
    (ht : TwistedTorsorStatement.{u})
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj G.X] [Smooth G.X.hom] [IsAffineHom G.X.hom]
    {Λ : Type v} [Group Λ]
    (v : (loop G).obj (CommAlgCat.of (CommRingCat.of K) K) →* Λ) (S : Set Λ) : Prop :=
  Function.Surjective v ∧
  ∃ P : IndSchemePresentation (grassmannian G), P.FiniteType ∧
    let A := CommAlgCat.of (CommRingCat.of K) K
    let Y := (Picard.functorOfTwists ht G).obj A
    letI : TopologicalSpace Y := P.geometricTopology
    ∃ (_ : SeparatelyContinuousMul Y) (q : Λ →* ComponentGroup Y),
      Function.Surjective q ∧ Finite q.ker ∧
      (∀ x, q (v x) = componentProjection Y (picardLoop ht G A x)) ∧
      ∀ m, q m = 1 ↔ m ∈ S

set_option maxHeartbeats 850000 in
/-- Extract the full component quotient from the neutral sequence, retaining
the boundary kernel when the sequence includes the dual calculation. -/
def CameralComponentQuotientStatement : Prop :=
  (∀ {K : Type u} [Field K] [IsAlgClosed K] (ht : TwistedTorsorStatement.{u})
    {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
    [IsCommMonObj G.X] [Smooth G.X.hom] [IsAffineHom G.X.hom] (d : G ⟶ H)
    {Λ : Type v} [Group Λ] (v : (loop G).obj (CommAlgCat.of (CommRingCat.of K) K) →* Λ),
    HasPicardComponentSequence ht d v →
    HasLoopComponentQuotient ht G v {m | ∃ z, v (sectionLoop G z) = m}) ∧
  ∀ {K : Type u} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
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
    (l : (loop G).obj (CommAlgCat.of (CommRingCat.of K) K) →*
      FixedWeil.points ρ (characterAction D.datum)
        (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)))
    (f : FixedWeil.points ρ (characterAction D.datum)
      (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)) →*
        Multiplicative (cocharacterRep D π).Coinvariants),
    HasPicardDualSequence.{u,v,r,t,z} D θ π ρ y ht d l f →
    HasLoopComponentQuotient ht G (f.comp l) {m | coinvariantMap D π m.toAdd = 0}

end Langlands.Ngo.Local
