import Langlands.Stabilization.Local.Weighted.Expansions.NormFibre
import Langlands.Stabilization.Local.Weighted.LocalRows
import Langlands.Endoscopy.MW.LeviRelevance
import Langlands.Endoscopy.TorusLLC.FundamentalComparison

/-! # Relevance and the trivial ambient Weil class -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Weil.Local.SepClosed
open scoped _root_.CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

set_option maxHeartbeats 2600000 in
/-- In the rational matching formulation of relevance, a single strong
correspondence on the fibre forces the pulled-back ambient class to be trivial. -/
def FibreRelevanceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X H : SourceSpace F} {Y Z : StableSpace F}
    {A : CompactInclusion X H} {B : AuxiliaryFibre Y Z}
    {m : LocalMatching X Y} {n : LocalMatching H Z}, NormFibre A B m n →
    (MW.LeviNorm.Relevant m.N.chart ↔
      ∃ δ : m.N.rows Y.E, (n.N.locus Z.E (B.point δ.val)).Nonempty) ∧
    (MW.LeviNorm.Relevant m.N.chart → MW.LeviNorm.Relevant n.N.chart ∧
      ∀ (t : LocalTriplet H), H.α = Iso.refl H.G →
      let ρ := localProjection F (AlgebraicClosure F)
      ∀ (L : TorusLLC.Correspondence ρ) (hL : TorusLLC.IsNaturalCorrespondence ρ L),
        t.law = TorusLLC.toTorusLaw ρ L hL →
        ∀ (D : CommGroupScheme (Spec (CommRingCat.of F))) (hD : IsTorus D.toGrp)
          (q : H.G ⟶ D.toGrp) (d : rationalPoints D.toGrp),
          (∀ x, rationalPoints.map q (A.j x) = d) →
          (∀ y : rationalPoints D.toGrp, ∃ z ∈ Subgroup.center (rationalPoints H.G),
            ∃ k : ℤ, y = rationalPoints.map q z * d ^ k) →
          ∀ (a : MW.CentralParameters ρ hD.isConnectedReductive_of_fieldSplitting)
            (b : MW.WeilCocycles t.pinning ρ),
            MW.InPinnedCoordinates t.triplet.reductive t.pinning ρ
              (MW.pullParameter ρ t.triplet.reductive hD.isConnectedReductive_of_fieldSplitting q a) b →
            MW.centralClass _ _ b = t.triplet.a →
              t.law.assign D hD a = 1 ∧ MW.SameParameter ρ a 1 ∧
              t.triplet.a = 1 ∧ H.D.ω = 1)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.FibreRelevanceStatement
