import Langlands.Endoscopy.CoTempered.MixedSourceLevis
import Langlands.Endoscopy.Classification.LocalPrincipalLifts

/-! # Simultaneous deep lifts at a mixed source -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts
open HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex BaseChange Filter
open scoped Classical
universe u v w i g r o a b d

namespace MixedSourceLevis
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {y x : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H}

namespace CutLevi
variable {s : Cuts x.G.degree} (P : CutLevi Y s)

/-- The inverse half modulus pulled back by the Levi chart. -/
def weight : P.M.X →* ℂ :=
  letI := H.topology
  (Units.coeHom ℂ).comp
    ((H.leviHalfModulus (Aubert.ActualCutComplex.shape s))⁻¹.comp P.e.toMonoidHom)

structure Level (φ : SchwartzBruhat P.M.X) where
  [na : NonarchimedeanGroup P.M.X]
  a : Subgroup.center P.M.X
  data : letI := H.topology
         Jacquet.DeepLevel
           (((Aubert.ActualCutComplex.shape s).leviEmbedding E.Carrier).comp P.e.toMonoidHom)
           ((Aubert.ActualCutComplex.shape s).unipotentSubgroup E.Carrier) P.weight a φ

/-- The ambient lift in the coordinates and measure of the principal twisted test. -/
def Level.lift {P : CutLevi Y s} {φ : SchwartzBruhat P.M.X} (C : P.Level φ)
    (n : ℕ) : SchwartzBruhat (D.gl x).glGroup.X :=
  letI := H.topology
  letI := H.generalLinearNonarchimedean x.G.degree
  letI := H.generalLinearT2Space x.G.degree
  letI := H.generalLinearLocallyCompactSpace x.G.degree
  letI := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  letI : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  letI := Y.target.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  letI := C.na
  Hecke.TestFunction.pullback Y.target.symm.toHomeomorph
    (C.data.lift ((D.gl x).glGroup.haar.map Y.target.symm) P.M.haar n)
end CutLevi

/-- Matching of ambient lifts for every sufficiently deep common translate,
with an independent ordinary level and central correction for each embedding. -/
def Charts.DeepMatching {Z : D.OrderedCuts x 0} {e : Z.rows.Relabel (D.packetRows x 0)}
    (A : Charts Z e Y) : Prop :=
  ∀ s hs (φ : SchwartzBruhat (A.cut s hs).M.X)
    (ψ : ∀ w : Indices.{u,max g b} x.G s, Test Z e (label x.G s w.down.val)),
    (∀ w : Indices.{u,max g b} x.G s, ∀ R ∈ A.levis s hs w.down.val, R.Matches φ (ψ w)) →
    ∃ (C : (A.cut s hs).Level φ)
      (C' : ∀ w : Indices.{u,max g b} x.G s, (Z.ordinaryChart e (label x.G s w.down.val)).Level (ψ w))
      (χ : Indices.{u,max g b} x.G s → ℂˣ),
      ∀ᶠ n : ℕ in atTop, ∀ R ∈ A.rows, R.Matches (C.lift n)
        (∑ w, ((χ w : ℂ) ^ n) • (C' w).lift n)

end MixedSourceLevis

open MixedSourceLevis

/-- Xu's Jacquet identity from the simultaneous matching of translated lifts,
for the actual complex with arbitrary input key. -/
def MixedSourceJacquetStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {y x : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H}
    {Z : D.OrderedCuts x 0} {e : Z.rows.Relabel (D.packetRows x 0)}
    (A : Charts Z e Y), A.Presents → A.DeepMatching → A.Jacquet

#check MixedSourceJacquetStatement
end Langlands.Endoscopy.CoTempered
