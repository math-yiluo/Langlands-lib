import Langlands.Endoscopy.CoTempered.MixedSourcePrincipal
import Langlands.Endoscopy.Classification.AubertNormChambers
import Langlands.Endoscopy.Classification.AubertLeviHaar

/-! # Principal transfer from the geometric norm chambers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts
open SimultaneousTransfer Langlands.GroupScheme TwistedAubert Filter HarmonicAnalysis
open MixedSourceLevis MixedComparisonKeys
open scoped Classical PointInstances
universe u v w i g r o a b d

namespace MixedSourceLevis
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {y x : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H}
    {Z : D.OrderedCuts x 0} {e : Z.rows.Relabel (D.packetRows x 0)}
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {L : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable L}
    {N : NormData α (Iso.refl T)} (M : Rational.MatchingData N P S)
    (C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
    [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X]

/-- The same norm datum is used for the translates at every depth. -/
def RationalRays (cut : ∀ s, reflect s = s → CutLevi Y s) : Prop :=
  ∀ s hs (φ : SchwartzBruhat (cut s hs).M.X)
    (ψ : ∀ j : Indices.{u,max g b} x.G s, Test Z e (label x.G s j.down.val)),
    ∃ (V : (cut s hs).Level φ)
      (U : ∀ j : Indices.{u,max g b} x.G s, (Z.ordinaryChart e (label x.G s j.down.val)).Level (ψ j))
      (χ : Indices.{u,max g b} x.G s → ℂˣ),
      IsCompact (V.preimage : Set (cut s hs).M.X) ∧
      (∀ j, IsCompact ((U j).preimage : Set (Z.ordinaryChart e (label x.G s j.down.val)).levi.X)) ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ (X : Set (cut s hs).M.X)
          (T : ∀ j : Indices.{u,max g b} x.G s, Set (Z.ordinaryChart e (label x.G s j.down.val)).levi.X),
          let R := (cut s hs).data
          let Q := fun j : Indices.{u,max g b} x.G s => (ordinaryDescent Z e (label x.G s j.down.val)).data
          R.OnRay V.ambient φ (V.a.val ^ n) X ∧
          (∀ j, (Q j).OnRay (U j).data.K (ψ j) ((U j).a.val ^ n) (T j)) ∧
          PinnedChambers N C.sourceModel J.targetModel (R.chart.i '' X)
            (fun j => (Q j).chart.i '' T j) ∧
          (∀ j, CentralRay M C J R (Q j) X (T j) V.a (U j).a (χ j) n)

end MixedSourceLevis

set_option maxHeartbeats 2500000 in
/-- Principal transfer for a source equipped with normalized rational matching
and geometric data for the translated chambers. -/
def MixedSourceGeometryStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    {x y : Key K} {β : ℂ} (X : KeyChange.{g,max g r,i,o,u,v,w,a,b,d} D H x y β)
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {L : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable L}
    {N : NormData α (Iso.refl T)} (M : Rational.MatchingData N P S)
    (C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
    [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X],
    D.UsesMatchingData x M C J → IsConnectedReductive T →
    Function.Involutive (D.gl x).twist →
    let Y := X.Y.atSource X.groupIndex
    Nonempty (∀ s, reflect s = s → CutLevi Y s) ∧
    ∀ (A : B.Models) (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
      (cut : ∀ s, reflect s = s → CutLevi Y s),
      A.Induction x 0 Z.ambient →
      (∀ q ∈ standard x.G, ∀ π : B.S.Irr (B.P x).group,
        (induced (Z.ordinaryChart e q) π).HasFiniteLength) →
      (∀ q ∈ standard x.G, ∀ π : B.S.Irr (B.P x).group,
        Oriented (B.group x) (induced (Z.ordinaryChart e q) π)
          (induced (Z.ordinaryChart e (mate x.G q)) π)) →
      (∀ q ∈ standard x.G, (Z.ordinaryChart e q).levi.ReductivePoints F) →
      RationalRays (Z := Z) (e := e) M C J cut →
      X.HasSourceLevis.{b,d,u,v,w,i,g,max g r,o,a,max g b} (B.duality A) ∧
      D.PrincipalAubert x (B.duality A) (D.L x).extendedTheta X.twisted

#check MixedSourceGeometryStatement
end Langlands.Endoscopy.CoTempered
