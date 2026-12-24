import Langlands.Endoscopy.Weighted.AuxiliaryPlace
import Langlands.Endoscopy.Weighted.InducedTransverseRoots

/-! # From local masses and rank-one integrals to auxiliary comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.LocalData.AuxiliaryPlace
open Nonstandard CentralProjection
open scoped ValuativeRel

universe u t v w a b c
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 16000

variable {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  {L : E.LocalData A π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
  {hc : E.HasChamber} {δ : UnramifiedQuotient K Γ} (X : L.AuxiliaryPlace hw hg hc δ)
  (he : InvariantFrame σ e) (b : RegularParameter δ ρ S)

/-- A nonzero unweighted integral shared by the ordinary and induced systems. -/
structure CommonMass (m : ℂ) : Prop where
  nonzero : m ≠ 0
  original : (X.data.U.localBlock (E.image b) (X.data.character b)).mass = m
  induced : ∀ j, ((X.data.Ui j).localBlock ((A j).restrict.map b) (fun _ => 1)).mass = m
  lower : ∀ N hn R hr,
    let B := (L.lowerModel hw hg hc N R hr).datum
    ((X.lower N hn R hr).U.localBlock (B.restrict.map b) (fun _ => 1)).mass = m

/-- Values for the smallest Levi containing the specified root. No value
is imposed on any induced row which omits that root. -/
structure CommonRootValue (i : D.I) (z : ℂ) : Prop where
  original : X.data.U.rootLeviValue X.normalized.integral.pinning
    (E.image b) (X.data.character b) i = z
  induced : ∀ j k, ((A j).index k).val = i →
    (X.data.Ui j).rootLeviValue (X.induced j).integral.pinning
      ((A j).restrict.map b) (fun _ => 1) k = z
  lower : ∀ N hn R hr,
    let B := (L.lowerModel hw hg hc N R hr).datum
    let Y := X.lower N hn R hr
    ∀ k, (B.index k).val = i → Y.U.rootLeviValue Y.normalized.integral.pinning
      (B.restrict.map b) (fun _ => 1) k = z

variable {Z : ToralPoint D (SeparableClosure K)} (hz : toralOrbit S Z = b.val)
  {m z : ℂ} {i : D.I}

include hz in
/-- Unit values outside `S` reduce comparison to the nonzero mass. -/
def comparisonOfUnit (hu : ToralPoint.UnitOutside K Z S) (hm : X.CommonMass b m) :
    (X.toAuxiliary he b).Comparison :=
  (X.toAuxiliary he b).comparisonOfConstant m hm.nonzero
    (X.data.U.constantOfMass_of_unit X.normalized.integral.pinning L.C.leviDirections he
      (X.data.character b) (E.projects b Z hz) (hu.mono E.subset) hm.original)
    (fun j => (X.data.Ui j).constantOfMass_of_unit (X.induced j).integral.pinning
      (E.directions A L.C.leviDirections hc j) (he.induced E A j) (fun _ => 1)
      ((A j).restrict.map_rep hz) ((A j).restrict_unit hu) (hm.induced j))
    (fun N hn R hr =>
      let B := (L.lowerModel hw hg hc N R hr).datum
      let Y := X.lower N hn R hr
      Y.U.constantOfMass_of_unit Y.normalized.integral.pinning
        (B.directions L.C.invariantCut hc ((L.C.invariantCut.cuts E).inter hr))
        (B.invariant (he.twist E)) (fun _ => 1) (B.restrict.map_rep hz)
        (B.restrict_unit hu) (hm.lower N hn R hr))

include hz in
theorem segmentOfTransverse (ht : ToralPoint.Transverse K Z S i) (hi : i ∉ M)
    (hm : X.CommonMass b m) (hv : X.CommonRootValue b i z) :
    (X.toAuxiliary he b).Segment i m z := by
  refine ⟨hi, hm.nonzero, ?_, ?_, ?_⟩
  · have hs := X.data.U.segment_of_transverse X.normalized.integral.pinning
      L.C.leviDirections he (E.image b) (X.data.character b)
      (E.projects b Z hz) (ht.mono E.subset hi)
    rw [hm.original, hv.original] at hs
    exact hs
  · intro j
    exact (A j).segmentBlock_of_transverse E L.C.invariantCut he (X.data.Ui j)
      (X.induced j).integral.pinning (E.directions A L.C.leviDirections hc j)
      (fun _ => 1) hz ht (hm.induced j) (hv.induced j)
  · intro N hn R hr
    let B := (L.lowerModel hw hg hc N R hr).datum
    let Y := X.lower N hn R hr
    exact B.segmentBlock_of_transverse E L.C.invariantCut he Y.U Y.normalized.integral.pinning
      (B.directions L.C.invariantCut hc ((L.C.invariantCut.cuts E).inter hr))
      (fun _ => 1) hz ht (hm.lower N hn R hr) (hv.lower N hn R hr)

include hz in
/-- The transverse comparison uses no proper-row comparison hypotheses. -/
def comparisonOfTransverse (ht : ToralPoint.Transverse K Z S i) (hi : i ∉ M)
    (hm : X.CommonMass b m) (hv : X.CommonRootValue b i z) :
    (X.toAuxiliary he b).Comparison :=
  (X.toAuxiliary he b).comparisonOfSegment (X.segmentOfTransverse he b hz ht hi hm hv)

end Langlands.Endoscopy.Weighted.RootInduction.LocalData.AuxiliaryPlace
