import Langlands.Endoscopy.CoTempered.MixedSourceDescent
import Langlands.Endoscopy.CoTempered.MixedSourceJacquet

/-! # Principal cuts of the mixed source on central rays -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts
open HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex BaseChange MeasureTheory Filter
open scoped Classical
universe u v w i g r o a b d

namespace MixedSourceLevis
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {y x : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H}

namespace CutLevi.Level
variable {s : Cuts x.G.degree} {P : CutLevi Y s} {φ : SchwartzBruhat P.M.X} (V : P.Level φ)

def ambient : OpenSubgroup (D.gl x).glGroup.X :=
  letI := H.topology
  OpenSubgroup.comap Y.target.symm.toMonoidHom Y.target.symm.continuous V.data.K

def preimage : OpenSubgroup P.M.X :=
  letI := H.topology
  V.data.preimage
end CutLevi.Level

/-- Use the constant terms from the same component-zero cuts that determine
ordinary Jacquet traces. -/
abbrev ordinaryDescent (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    (q : Label x.G) : (Z.ordinaryChart e q).Constant :=
  Z.ambient.ordinaryConstant (B.acting_zero x) (Z.ambientIndex e q)

/-- Use precisely the measured restrictions of the rows at the input key. -/
def ofRows (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    (P : ∀ s, reflect s = s → CutLevi Y s) (rows : D.PrincipalRows x) : Charts Z e Y where
  cut := P
  rows := rows
  levis := by
    letI := H.topology
    letI := H.valuativeRel
    letI := H.localField
    exact fun s hs c => MixedSourceDescent.restrictions F (P s hs).data
      (ordinaryDescent Z e (label x.G s c)).data rows

variable {Z : D.OrderedCuts x 0} {e : Z.rows.Relabel (D.packetRows x 0)}

/-- Analytic and geometric data for the normalized translates. No matching of
lifted tests or Jacquet modules is assumed. -/
def Charts.Rays (A : Charts Z e Y) (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Prop :=
  letI := H.topology
  letI := H.valuativeRel
  letI := H.localField
  (D.gl x).glGroup.haar.IsMulRightInvariant ∧
  (connected (B.group x)).haar.IsMulRightInvariant ∧
  (∀ s hs, (A.cut s hs).M.haar.IsMulRightInvariant) ∧
  (∀ s, reflect s = s → ∀ c ∈ weyl x.G s, (Z.ordinaryChart e (label x.G s c)).levi.haar.IsMulRightInvariant) ∧
  ∀ s hs (φ : SchwartzBruhat (A.cut s hs).M.X)
    (ψ : ∀ j : Indices.{u,max g b} x.G s, Test Z e (label x.G s j.down.val)),
    ∃ (V : (A.cut s hs).Level φ)
      (U : ∀ j : Indices.{u,max g b} x.G s, (Z.ordinaryChart e (label x.G s j.down.val)).Level (ψ j))
      (χ : Indices.{u,max g b} x.G s → ℂˣ),
      IsCompact (V.preimage : Set (A.cut s hs).M.X) ∧
      (∀ j, IsCompact ((U j).preimage : Set (Z.ordinaryChart e (label x.G s j.down.val)).levi.X)) ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ (C : Set (A.cut s hs).M.X)
          (T : ∀ j : Indices.{u,max g b} x.G s, Set (Z.ordinaryChart e (label x.G s j.down.val)).levi.X),
          let P := (A.cut s hs).data
          let Q := fun j : Indices.{u,max g b} x.G s => (ordinaryDescent Z e (label x.G s j.down.val)).data
          P.OnRay V.ambient φ (V.a.val ^ n) C ∧
          (∀ j, (Q j).OnRay (U j).data.K (ψ j) ((U j).a.val ^ n) (T j)) ∧
          (∀ R ∈ A.rows, R.Incidence (P.chart.i '' C) (fun j => (Q j).chart.i '' T j)) ∧
          (∀ j, Deforms F P (Q j) A.rows C (T j) (V.a ^ n) ((U j).a ^ n) (χ j ^ n))

end MixedSourceLevis
open MixedSourceLevis SimultaneousTransfer

set_option maxHeartbeats 1200000 in
/-- Construct the matching and Jacquet comparisons needed at a source chart. -/
def MixedSourceRaysStatement : Prop :=
  MixedSourceDescentStatement.{b,max g b,g,g,b,g} → MixedSourceJacquetStatement.{u,v,w,i,g,r,o,a,b,d} →
  Bifactor.LeviBifactorStatement.{b,b,g} → CentralFamilyStatement.{b,g,g,b,g} →
  Descent.ChamberStatement.{g,b} → Descent.ChamberStatement.{g,g} →
  Descent.StrictOrbitStatement.{g,b} → Descent.StrictOrbitStatement.{g,g} →
  Jacquet.DeepLevel.DeepCosetsStatement.{b,b} → Jacquet.DeepLevel.DeepCosetsStatement.{g,g} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {y x : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H}
    (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    (P : ∀ s, reflect s = s → CutLevi Y s) (rows : D.PrincipalRows x),
    let A := ofRows F Z e P rows
    D.PresentsRows x rows → Replete rows → A.TraceCharts → A.Rays F →
    A.Presents ∧ A.MatchesConstants ∧ A.Jacquet

#check MixedSourceRaysStatement
end Langlands.Endoscopy.CoTempered
