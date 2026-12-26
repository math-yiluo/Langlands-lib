import Langlands.Endoscopy.Classification.LocalAubertInput

/-! # Reading the actual twisted Aubert complex in the source coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.GLTransport
open Aubert Aubert.ActualCutComplex Aubert.Twisted Langlands.GeneralLinear BaseChange
open MeasureTheory HarmonicAnalysis TwistedAubert AubertFamily
universe u v w i g r o a b d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
  {D : Transfers.{u,v,w,i,g,r,o,a} B} {y x : Key K}
  {H : E.TopologicalData} (Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H)

/-- Keep the input, the operator and all cuts, using the source chart for the output too. -/
def atSource (h : y.G = x.G) : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y y H := by
  obtain ⟨G, e, ψ⟩ := y
  obtain ⟨G', e', ψ'⟩ := x
  change G = G' at h
  subst G'
  exact ⟨Y.X, Y.shape, Y.supported, Y.source, Y.source, Y.oldTwist, Y.oldTwist, Y.input, Y.operator⟩

/-- In source coordinates the input trace is the prescribed extended character. -/
theorem atSource_inputTrace (h : y.G = x.G) :
    (Y.atSource h).inputTrace = (D.L y).extendedTheta := by
  have hid : ∀ z, (Y.atSource h).changeGL z = z := by
    obtain ⟨G, e, ψ⟩ := y
    obtain ⟨G', e', ψ'⟩ := x
    change G = G' at h
    subst G'
    let := H.topology
    exact fun z => Y.source.apply_symm_apply z
  have hm : (Y.atSource h).SameHaar := by
    unfold SameHaar
    rw [show ⇑(Y.atSource h).changeGL = id from funext hid, Measure.map_id]
  funext f
  refine ((Y.atSource h).inputTrace_eq hm f).trans ?_
  apply congrArg (D.L y).extendedTheta
  apply Subtype.ext
  funext z
  change f.val ((Y.atSource h).changeGL.symm z) = f.val z
  rw [← hid ((Y.atSource h).changeGL.symm z), ContinuousMulEquiv.apply_symm_apply]

set_option maxHeartbeats 750000 in
/-- For compatible Haar measures, evaluating the cuts in source coordinates is the same
as evaluating them in target coordinates after pulling the test back to the target. -/
theorem atSource_cuts (h : y.G = x.G) (hm : Y.SameHaar)
    (f : SchwartzBruhat (D.gl y).glGroup.X) :
    (Y.atSource h).cuts f = Y.cuts (Hecke.TestFunction.pullback Y.changeGL.toHomeomorph f) := by
  obtain ⟨G, e, ψ⟩ := y
  obtain ⟨G', e', ψ'⟩ := x
  change G = G' at h
  subst G'
  let y : Key K := ⟨G, e, ψ⟩
  let x : Key K := ⟨G, e', ψ'⟩
  let := H.topology
  let := H.generalLinearTopologicalGroup G.degree
  let := H.generalLinearT2Space G.degree
  let := H.generalLinearLocallyCompactSpace G.degree
  let : TotallyDisconnectedSpace (Langlands.GeneralLinear G.degree E.Carrier) := Y.disconnected
  let := borel (Langlands.GeneralLinear G.degree E.Carrier)
  let : BorelSpace (Langlands.GeneralLinear G.degree E.Carrier) := ⟨rfl⟩
  have hμ : (D.gl y).glGroup.haar.map Y.source.symm = (D.gl x).glGroup.haar.map Y.target.symm := by
    have hm' : (D.gl x).glGroup.haar.map Y.changeGL = (D.gl y).glGroup.haar := hm
    have hs : Measurable (⇑Y.source.symm) := Y.source.symm.continuous.measurable
    have hc : Measurable (⇑Y.changeGL) := Y.changeGL.continuous.measurable
    rw [← hm', Measure.map_map hs hc]
    congr 1
    funext z
    exact Y.source.symm_apply_apply (Y.target.symm z)
  have hf : Hecke.TestFunction.pullback Y.source.toHomeomorph f =
      Hecke.TestFunction.pullback Y.target.toHomeomorph
        (Hecke.TestFunction.pullback Y.changeGL.toHomeomorph f) := by
    apply Subtype.ext
    funext z
    change f.val (Y.source z) = f.val (Y.source (Y.target.symm (Y.target z)))
    rw [Y.target.symm_apply_apply]
  let := Y.source.symm.isHaarMeasure_map (D.gl y).glGroup.haar
  let := Y.target.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  rw [← (Y.atSource rfl).euler_eq_cuts, ← Y.euler_eq_cuts]
  let trace (μ : Measure (Langlands.GeneralLinear G.degree E.Carrier)) [μ.IsHaarMeasure]
      (φ : SchwartzBruhat (Langlands.GeneralLinear G.degree E.Carrier)) :=
    Y.X.traceDiagram.alternating μ (Y.shape.length - 1) φ
  have aux (μ ν : Measure (Langlands.GeneralLinear G.degree E.Carrier))
      [μ.IsHaarMeasure] [ν.IsHaarMeasure] (he : μ = ν) : trace μ = trace ν := by
    subst ν
    rfl
  exact congr (aux _ _ hμ) hf

end Langlands.Endoscopy.Classification.PacketTable.GLTransport
