import Langlands.Endoscopy.Classification.LocalAubertTrace
import Langlands.Endoscopy.TwistedAubert.GLTerminal
import Langlands.Endoscopy.TwistedAubert.GLTrace
import Langlands.Representation.Filtration.CentralEigenspaceSplitting

/-! # The virtual twisted GL distribution in packet coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Aubert Aubert.ActualCutComplex Aubert.Twisted Langlands.GeneralLinear BaseChange
open MeasureTheory HarmonicAnalysis TwistedAubert AubertFamily
universe u v w i g r o a l b d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}

/-- The actual cut complex at the standard degree. Its input representation and
operator come from the old key, and both group identifications carry the twist. -/
structure GLComparison (D : Transfers.{u,v,w,i,g,r,o,a} B) {x : Key K} (s : B.Swap x)
    (H : E.TopologicalData) where
  X : GLComplex.{b,d} H x.G.degree
  shape : BlockShape x.G.degree
  supported : X.Supported shape
  source : letI := H.topology; Langlands.GeneralLinear x.G.degree E.Carrier ≃ₜ* (D.gl s.original).glGroup.X
  target : letI := H.topology; Langlands.GeneralLinear x.G.degree E.Carrier ≃ₜ* (D.gl x).glGroup.X
  oldTwist : ∀ g, source (X.θ g) = (D.gl s.original).twist (source g)
  newTwist : ∀ g, target (X.θ g) = (D.gl x).twist (target g)
  input : letI := H.topology; X.A.representation.Equiv (glRep D s.original source)
  operator : ∀ z, input (X.T z) = (D.gl s.original).extension (input z)

namespace GLComparison
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} {x : Key K} {s : B.Swap x}
  {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H)

theorem irreducible_input : letI := H.topology
    Y.X.A.representation.IsIrreducible := by
  let := H.topology
  exact (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv Y.input).mpr
    ((isIrreducible_comp_continuousMulEquiv_iff _ Y.source).mpr
      (D.gl s.original).rep.val.exists_eq.choose_spec.choose)

include Y in
theorem disconnected : letI := H.topology
    TotallyDisconnectedSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := by
  let := H.topology
  exact ⟨isTotallyDisconnected_of_image Y.target.continuous.continuousOn
    Y.target.injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-- The distribution on twisted tests, with the measure of the target row. -/
def cuts : Twisted D x :=
  letI := H.topology
  letI := H.generalLinearTopologicalGroup x.G.degree
  letI := H.generalLinearT2Space x.G.degree
  letI := H.generalLinearLocallyCompactSpace x.G.degree
  letI := Y.disconnected
  letI := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  letI : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  letI := Y.target.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  fun f => ∑ t : Cuts x.G.degree with reflect t = t,
    (-1 : ℂ) ^ (t.filter fun j => j ≤ roots x.G.degree j).card *
      twistedDistribution ((D.gl x).glGroup.haar.map Y.target.symm) _ (Y.X.term_admissible t)
        (cutOperator (diagram H (action H Y.X.A))
          (unsigned H Y.X.θ Y.X.A Y.X.T Y.X.ht Y.X.m Y.X.c) t)
        (Hecke.TestFunction.pullback Y.target.toHomeomorph f)

theorem euler_eq_cuts :
    letI := H.topology
    letI := H.generalLinearTopologicalGroup x.G.degree
    letI := H.generalLinearT2Space x.G.degree
    letI := H.generalLinearLocallyCompactSpace x.G.degree
    letI := Y.disconnected
    letI := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
    letI : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
    euler D x Y.target Y.X.traceDiagram (Y.shape.length - 1) = Y.cuts := by
  let := H.topology
  let := H.generalLinearTopologicalGroup x.G.degree
  let := H.generalLinearT2Space x.G.degree
  let := H.generalLinearLocallyCompactSpace x.G.degree
  let := Y.disconnected
  let := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  let : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  let := Y.target.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  funext f
  exact Y.X.trace_cuts Y.shape Y.supported ((D.gl x).glGroup.haar.map Y.target.symm)
    (Hecke.TestFunction.pullback Y.target.toHomeomorph f)

/-- Comparison on a single vector with nonzero image in the target. -/
def Detects (β : ℂ) : Prop :=
  letI := H.topology
  let k := Y.shape.length - 1
  ∃ t : (Y.X.last k).val.representation.IntertwiningMap (glRep D x Y.target),
    Y.X.traceDiagram.Detects k (t.comp (Y.X.projection k)) (D.gl x).extension.toLinearMap β

set_option maxHeartbeats 600000 in
theorem normalized {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    (h : Y.Detects (U.R.beta (B.P x).blocks)) : U.Normalized D x Y.cuts := by
  let := H.topology
  let := H.generalLinearTopologicalGroup x.G.degree
  let := H.generalLinearT2Space x.G.degree
  let := H.generalLinearLocallyCompactSpace x.G.degree
  let := Y.disconnected
  let := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  let : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  obtain ⟨t,ht⟩ := h
  have hne : t ≠ 0 := by
    intro he
    obtain ⟨z,hz,_⟩ := ht
    apply hz
    rw [Representation.IntertwiningMap.comp_apply, he]
    rfl
  have hirr : (glRep D x Y.target).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ Y.target).mpr
      (D.gl x).rep.val.exists_eq.choose_spec.choose
  have hq := Y.X.resolves_comp Y.shape Y.supported Y.irreducible_input hirr t hne
  rw [← Y.euler_eq_cuts]
  exact U.normalized_euler D x Y.target Y.X.traceDiagram _ _ hq Y.X.θ Y.newTwist
    (Y.X.equivariant _) ht

end GLComparison
end Langlands.Endoscopy.Classification.PacketTable
