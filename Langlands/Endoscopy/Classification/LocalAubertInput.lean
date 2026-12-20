import Langlands.Endoscopy.Classification.LocalAubertGL
import Langlands.BaseChange.PseudoCoefficient

/-! # The input character in the principal comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Aubert Aubert.ActualCutComplex Aubert.Twisted Langlands.GeneralLinear BaseChange MeasureTheory HarmonicAnalysis TwistedAubert AubertFamily
universe u v w i g r o a b d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}

/-- The actual cut complex at the standard degree. Its input representation and
operator come from an arbitrary source key, and both group identifications carry the twist. -/
structure GLTransport (D : Transfers.{u,v,w,i,g,r,o,a} B) (y x : Key K)
    (H : E.TopologicalData) where
  X : GLComplex.{b,d} H x.G.degree
  shape : BlockShape x.G.degree
  supported : X.Supported shape
  source : letI := H.topology; Langlands.GeneralLinear x.G.degree E.Carrier ≃ₜ* (D.gl y).glGroup.X
  target : letI := H.topology; Langlands.GeneralLinear x.G.degree E.Carrier ≃ₜ* (D.gl x).glGroup.X
  oldTwist : ∀ g, source (X.θ g) = (D.gl y).twist (source g)
  newTwist : ∀ g, target (X.θ g) = (D.gl x).twist (target g)
  input : letI := H.topology; X.A.representation.Equiv (glRep D y source)
  operator : ∀ z, input (X.T z) = (D.gl y).extension (input z)

namespace GLTransport
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} {y x : Key K}
  {H : E.TopologicalData} (Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H)

theorem irreducible_input : letI := H.topology
    Y.X.A.representation.IsIrreducible := by
  let := H.topology
  exact (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv Y.input).mpr
    ((isIrreducible_comp_continuousMulEquiv_iff _ Y.source).mpr
      (D.gl y).rep.val.exists_eq.choose_spec.choose)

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

/-- Change coordinates from the GL group of the output to that of the input. -/
def changeGL : (D.gl x).glGroup.X ≃ₜ* (D.gl y).glGroup.X :=
  letI := H.topology
  Y.target.symm.trans Y.source

theorem changeGL_twist (z : (D.gl x).glGroup.X) :
    Y.changeGL ((D.gl x).twist z) = (D.gl y).twist (Y.changeGL z) := by
  let := H.topology
  obtain ⟨g,rfl⟩ := Y.target.surjective z
  rw [← Y.newTwist]
  change Y.source (Y.target.symm (Y.target _)) = (D.gl y).twist (Y.source (Y.target.symm (Y.target g)))
  rw [Y.target.symm_apply_apply, Y.target.symm_apply_apply, Y.oldTwist]

def SameHaar : Prop :=
  (D.gl x).glGroup.haar.map Y.changeGL = (D.gl y).glGroup.haar

/-- Trace of the actual input action and operator in the coordinates and
measure used for the cuts. -/
def inputTrace : Twisted D x :=
  letI := H.topology
  letI := H.generalLinearTopologicalGroup x.G.degree
  letI := H.generalLinearT2Space x.G.degree
  letI := H.generalLinearLocallyCompactSpace x.G.degree
  letI := Y.disconnected
  letI := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  letI : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  letI := Y.target.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  fun f => twistedDistribution ((D.gl x).glGroup.haar.map Y.target.symm) Y.X.A.representation
    (glFiniteLengthAdmissibility E H x.G.degree Y.X.A Y.X.finite) Y.X.T.toLinearMap
    (Hecke.TestFunction.pullback Y.target.toHomeomorph f)

theorem inputTrace_eq (hm : Y.SameHaar) (f : SchwartzBruhat (D.gl x).glGroup.X) :
    Y.inputTrace f = (D.L y).extendedTheta
      (Hecke.TestFunction.pullback Y.changeGL.symm.toHomeomorph f) := by
  let := H.topology
  let := H.generalLinearTopologicalGroup x.G.degree
  let := H.generalLinearT2Space x.G.degree
  let := H.generalLinearLocallyCompactSpace x.G.degree
  let := Y.disconnected
  let := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  let : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  let μ := (D.gl x).glGroup.haar.map Y.target.symm
  let := Y.target.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  have ha : IsAdmissible (glRep D y Y.source) :=
    isAdmissible_comp_continuousMulEquiv _ Y.source (D.gl y).rep.property
  have ht := twistedDistribution_eq_of_equivariant μ Y.X.A.representation
    (glFiniteLengthAdmissibility E H x.G.degree Y.X.A Y.X.finite) _ ha Y.X.T.toLinearMap
    (D.gl y).extension.toLinearMap Y.input.toLinearEquiv
    (fun z v => LinearMap.congr_fun (Y.input.toIntertwiningMap.isIntertwining' z) v) Y.operator
  have he : μ.map Y.source = (D.gl y).glGroup.haar := by
    have hs : Measurable Y.source := Y.source.continuous.measurable
    have ht' : Measurable Y.target.symm := Y.target.symm.continuous.measurable
    exact (Measure.map_map hs ht').trans hm
  refine (LinearMap.congr_fun ht (Hecke.TestFunction.pullback Y.target.toHomeomorph f)).trans ?_
  refine (twistedDistribution_comp_equiv Y.source μ _ (D.gl y).rep.property ha
    (D.gl y).extension.toLinearMap _).trans ?_
  let := Y.source.isHaarMeasure_map μ
  have aux (ν : Measure (D.gl y).glGroup.X) [ν.IsHaarMeasure]
      (hν : ν = (D.gl y).glGroup.haar) :
      twistedDistribution ν _ (D.gl y).rep.property (D.gl y).extension.toLinearMap
        (Hecke.TestFunction.pullback Y.changeGL.symm.toHomeomorph f) =
      (D.L y).extendedTheta (Hecke.TestFunction.pullback Y.changeGL.symm.toHomeomorph f) := by
    subst ν
    rfl
  exact aux _ he

set_option maxHeartbeats 700000 in
/-- The signed trace comparison is independent of temperedness. -/
theorem signed {β : ℂ} (h : Y.Detects β) (f : SchwartzBruhat (D.gl x).glGroup.X) :
    Y.cuts f = β * (D.L x).extendedTheta f := by
  let := H.topology
  let := H.generalLinearTopologicalGroup x.G.degree
  let := H.generalLinearT2Space x.G.degree
  let := H.generalLinearLocallyCompactSpace x.G.degree
  let := Y.disconnected
  let := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  let : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  let := Y.target.symm.isHaarMeasure_map (D.gl x).glGroup.haar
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
  have ha : IsAdmissible (glRep D x Y.target) :=
    isAdmissible_comp_continuousMulEquiv _ Y.target (D.gl x).rep.property
  have hq := Y.X.resolves_comp Y.shape Y.supported Y.irreducible_input hirr t hne
  have hA : ∀ g z, (D.gl x).extension.toLinearMap (glRep D x Y.target g z) =
      glRep D x Y.target (Y.X.θ g) ((D.gl x).extension.toLinearMap z) := by
    intro g z
    change (D.gl x).extension
      (((D.gl x).glGroup.model (D.gl x).rep).representation (Y.target g) z) =
      ((D.gl x).glGroup.model (D.gl x).rep).representation
        (Y.target (Y.X.θ g)) ((D.gl x).extension z)
    rw [Y.newTwist, (D.gl x).intertwines]
  rw [← Y.euler_eq_cuts]
  unfold euler
  rw [Y.X.traceDiagram.alternating_signed _ _ hirr ha _ hq
    Y.X.θ _ (Y.X.equivariant _) hA β ht]
  congr 1
  have hcomp : (glRep D x Y.target).comp Y.target.symm.toMonoidHom =
      ((D.gl x).glGroup.model (D.gl x).rep).representation := by
    ext g v
    change ((D.gl x).glGroup.model (D.gl x).rep).representation (Y.target (Y.target.symm g)) v = _
    rw [Y.target.apply_symm_apply]
  have htr := twistedDistribution_comp_equiv Y.target.symm (D.gl x).glGroup.haar
    (glRep D x Y.target) ha (hcomp.symm ▸ (D.gl x).rep.property) (D.gl x).extension.toLinearMap f
  refine htr.symm.trans ?_
  change _ = twistedDistribution (D.gl x).glGroup.haar
    ((D.gl x).glGroup.model (D.gl x).rep).representation (D.gl x).rep.property
    (D.gl x).extension.toLinearMap f
  congr 2

end GLTransport

namespace GLComparison
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} {x : Key K} {s : B.Swap x}
  {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H)

/-- Forget the temperedness of the source and keep both GL charts. -/
def transport : GLTransport D s.original x H where
  X := Y.X
  shape := Y.shape
  supported := Y.supported
  source := Y.source
  target := Y.target
  oldTwist := Y.oldTwist
  newTwist := Y.newTwist
  input := Y.input
  operator := Y.operator

def SameMatching : Prop :=
  ∀ f t, (D.L x).matching (D.L x).principal f t →
    (D.L s.original).matching (D.L s.original).principal
      (Hecke.TestFunction.pullback Y.transport.changeGL.symm.toHomeomorph f)
      (cast (congrArg B.S.ConnectedTest
        (B.unique ((B.group_eq x).trans (B.group_eq s.original).symm))) t)

theorem principalKeys (hm : Y.transport.SameHaar) (hk : Y.SameMatching) :
    ∀ f t, (D.L x).matching (D.L x).principal f t →
      ∃ f', (D.L s.original).matching (D.L s.original).principal f'
        (cast (congrArg B.S.ConnectedTest
          (B.unique ((B.group_eq x).trans (B.group_eq s.original).symm))) t) ∧
        Y.transport.inputTrace f = (D.L s.original).extendedTheta f' :=
  fun f t h => ⟨_, hk f t h, Y.transport.inputTrace_eq hm f⟩

end GLComparison
end Langlands.Endoscopy.Classification.PacketTable
