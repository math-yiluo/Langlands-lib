import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientMass
import Langlands.Endoscopy.CoTempered.ConnectedReorder
import Langlands.Endoscopy.CoTempered.ReorderTransport
import Langlands.Endoscopy.CoTempered.ReorderCoefficients

/-! # Reordering from a convergent integral on a model of the open subgroup -/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Aubert.General Induction Plancherel Plancherel.StandardIntertwining
  Jacquet.Localization GenericIntertwining

universe g r s t
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

variable {G H : Type g} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

private theorem compact_transport {U : Subgroup H} {V : Subgroup G} (e : U ≃ₜ* V)
    (h : IsLimitOfCompactSubgroups U) : IsLimitOfCompactSubgroups V := by
  intro C hC
  obtain ⟨L, hL, hCL⟩ := h _ (hC.image e.symm.continuous)
  refine ⟨L.map e.toMonoidHom, hL.image e.continuous, ?_⟩
  intro x hx
  exact ⟨e.symm x, hCL ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] {P Q M U V : Subgroup G}
  [MeasurableSpace (U.subgroupOf V)] [BorelSpace (U.subgroupOf V)]
  [MeasurableSpace (QuotientSpace (U := U) V)]

/-- Conditions on a pair of standard radicals at a single parameter. -/
def ReorderDomain (d : IsSemidirectDecomposition P M U) (c : IsClosed (U : Set G))
    (d' : IsSemidirectDecomposition Q M V) (c' : IsClosed (V : Set G))
    (π : SmoothRep.{0,g,r} ℂ M) (ν : Measure (QuotientSpace (U := U) V)) : Prop :=
  IsLimitOfCompactSubgroups U ∧ IsLimitOfCompactSubgroups V ∧
    SquaredModulusCompatibility d c d' c' ∧ domain d c V π ν = ⊤

namespace ReorderDomain

/-- The measures entering the Weil formula for the common-Levi quotient. -/
structure Measures (U V : Subgroup G) [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace (U.subgroupOf V)] [BorelSpace (U.subgroupOf V)]
    [MeasurableSpace (QuotientSpace (U := U) V)] [BorelSpace (QuotientSpace (U := U) V)]
    (ν : Measure (QuotientSpace (U := U) V)) where
  radical : Measure V
  intersection : Measure (U.subgroupOf V)
  [haar : IsHaarMeasure radical]
  [regular : radical.Regular]
  [right : IsMulRightInvariant radical]
  [haarI : IsHaarMeasure intersection]
  [regularI : intersection.Regular]
  [rightI : IsMulRightInvariant intersection]
  compatible : QuotientIntegration.IsCompatible (U.subgroupOf V) radical intersection ν

section Change
open ConnectedReorder GroupTransport
variable {K : OpenSubgroup G} [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
  {P₀ Q₀ M₀ U₀ V₀ : Subgroup H}
  (i : U ≤ K.toSubgroup) (j : V ≤ K.toSubgroup)
  (e : H ≃ₜ* K.toSubgroup)
  (hU : ∀ x : H, x ∈ U₀ ↔ e x ∈ U.subgroupOf K.toSubgroup)
  (hV : ∀ x : H, x ∈ V₀ ↔ e x ∈ V.subgroupOf K.toSubgroup)

/-- First identify the quotient inside the open subgroup, then forget
membership in that subgroup. -/
def chart : QuotientSpace (U := U₀) V₀ ≃ₜ QuotientSpace (U := U) V :=
  (ambientEquivQuotient e hU hV).trans
    (QuotientIntegration.leftQuotientHomeomorph (subgroupOfContinuousEquiv j)
      _ _ (fun _ => Iff.rfl))

variable [K.toSubgroup.Normal] [K.toSubgroup.FiniteIndex]
  [LocallyCompactSpace H] [NonarchimedeanGroup H]
  [MeasurableSpace (U₀.subgroupOf V₀)] [BorelSpace (U₀.subgroupOf V₀)]
  [BorelSpace (QuotientSpace (U := U) V)]
  [MeasurableSpace (QuotientSpace (U := U₀) V₀)] [BorelSpace (QuotientSpace (U := U₀) V₀)]
  {d₀ : IsSemidirectDecomposition P₀ M₀ U₀} {c₀ : IsClosed (U₀ : Set H)}
  {d₁ : IsSemidirectDecomposition Q₀ M₀ V₀} {c₁ : IsClosed (V₀ : Set H)}
  {W : SmoothRep.{0,g,s} ℂ M₀} {ν₀ : Measure (QuotientSpace (U := U₀) V₀)}

include i in
/-- Transfer both compact exhaustion conditions and the two analytic facts.
Only the total quotient measure comparison is needed. -/
theorem extend (d : IsSemidirectDecomposition P M U) (c : IsClosed (U : Set G))
    (d' : IsSemidirectDecomposition Q M V) (c' : IsClosed (V : Set G))
    (hP : ∀ x : H, x ∈ P₀ ↔ e x ∈ P.subgroupOf K.toSubgroup)
    (hM : ∀ x : H, x ∈ M₀ ↔ e x ∈ M.subgroupOf K.toSubgroup)
    (π : SmoothRep.{0,g,r} ℂ M) (ν : Measure (QuotientSpace (U := U) V))
    (hν : MeasurePreserving (chart j e hU hV) ν₀ ν)
    (Φ : W.representation.Equiv (SmoothRep.pullback (subgroupEquiv e hM) (restrict K π)).representation)
    (B : ReorderDomain d₀ c₀ d₁ c₁ W ν₀) : ReorderDomain d c d' c' π ν := by
  let R := ConnectedReorder.chart (M := M) ⟨P, U, d, c⟩ i (ReorderTransport.split d i)
  let S := ConnectedReorder.chart (M := M) ⟨Q, V, d', c'⟩ j (ReorderTransport.split d' j)
  let : MeasurableSpace (innerQuotient R S) := borel _
  let : BorelSpace (innerQuotient R S) := ⟨rfl⟩
  let : MeasurableSpace ((U.subgroupOf K.toSubgroup).subgroupOf (V.subgroupOf K.toSubgroup)) := borel _
  let : BorelSpace ((U.subgroupOf K.toSubgroup).subgroupOf (V.subgroupOf K.toSubgroup)) := ⟨rfl⟩
  let a := ambientEquivQuotient e hU hV
  let ν' : Measure (innerQuotient R S) := ν₀.map a
  have h₀ : MeasurePreserving a ν₀ ν' := ⟨a.measurable, rfl⟩
  have h₁ : MeasurePreserving (quotient R S) ν' ν := by
    refine ⟨(quotient R S).measurable, ?_⟩
    rw [show ν' = ν₀.map a from rfl, Measure.map_map (quotient R S).measurable a.measurable]
    exact hν.map_eq
  obtain ⟨sq, conv⟩ := ReorderTransport.transfer e hP hM hU hV
    R.dec₀ (c.preimage continuous_subtype_val) S.dec₀ (c'.preimage continuous_subtype_val)
    d₀ c₀ d₁ c₁ ν' ν₀ h₀ (restrict K π) W Φ B.2.2.1 B.2.2.2
  exact ⟨compact_transport ((subgroupEquiv e hU).trans (subgroupOfContinuousEquiv i)) B.1,
    compact_transport ((subgroupEquiv e hV).trans (subgroupOfContinuousEquiv j)) B.2.1,
    squared R S sq, full R S π ν' ν h₁ conv⟩

open QuotientIntegration

/-- Push forward both Haar measures and the quotient measure without rescaling. -/
def Measures.map [MeasurableSpace V₀] [BorelSpace V₀] [MeasurableSpace V] [BorelSpace V]
    (m : Measures U₀ V₀ ν₀) : Measures U V (ν₀.map (chart j e hU hV)) := by
  let a := (subgroupEquiv e hV).trans (subgroupOfContinuousEquiv j)
  let b := subgroupContinuousMulEquiv a (U₀.subgroupOf V₀) (U.subgroupOf V) (fun x => (hU x).symm)
  let := m.haar
  let := m.regular
  let := m.right
  let := m.haarI
  let := m.regularI
  let := m.rightI
  let : IsMulRightInvariant (m.intersection.map b) := isMulRightInvariant_map b m.intersection
  exact { radical := m.radical.map a
          intersection := m.intersection.map b
          haar := a.isHaarMeasure_map m.radical
          regular := Measure.Regular.map a.toHomeomorph
          right := isMulRightInvariant_map a m.radical
          haarI := b.isHaarMeasure_map m.intersection
          regularI := Measure.Regular.map b.toHomeomorph
          compatible := isCompatible_map_equiv a _ _ b (fun _ => rfl) (chart j e hU hV)
            (fun _ => rfl) _ _ _ m.compatible }

end Change

section Matched
variable [T2Space G] {D E : Parabolic G} {w : Lift D E} [MeasurableSpace w.domain]
  [MeasurableSpace w.pullback.N] [BorelSpace w.pullback.N]
  [MeasurableSpace (D.N.subgroupOf w.pullback.N)] [BorelSpace (D.N.subgroupOf w.pullback.N)]
  [MeasurableSpace (QuotientSpace (U := D.N) w.pullback.N)]
  [BorelSpace (QuotientSpace (U := D.N) w.pullback.N)]
  {π : SmoothRep.{0,g,r} ℂ D.M} {ν : Measure (QuotientSpace (U := D.N) w.pullback.N)}
  (B : ReorderDomain D.split D.closed w.pullback.split w.pullback.closed π ν)
  (m : Measures D.N w.pullback.N ν) (closed : IsClosed (D.M : Set G))
  (τ : Representation ℂ D.M π) (smooth : IsSmooth τ) (Φ : τ.Equiv π.representation)
  (c : ℂ) (hc : c ≠ 0)

/-- Build both reordering maps with one scalar and one quotient measure. -/
def matched : MatchedReorder w π := by
  let := m.haar
  let := m.regular
  let := m.right
  let := m.haarI
  let := m.regularI
  let := m.rightI
  let : LocallyCompactSpace w.pullback.N := w.pullback.closed.locallyCompactSpace
  let : ν.Regular := m.compatible.regular
  let : ν.IsOpenPosMeasure := m.compatible.isOpenPosMeasure
  exact MatchedReorder.ofFull (w := w) (π := π)
    (isUnimodularModulus_of_isLimitOfCompactSubgroups _ _ B.1)
    (isUnimodularModulus_of_isLimitOfCompactSubgroups _ _ B.2.1)
    ν m.radical m.intersection m.compatible closed B.2.2.1 B.2.2.2 τ smooth Φ c hc

/-- The scalar tests only use values at the identity. The integration
measure on the lift quotient is the image under conjugation. -/
def tests [BorelSpace w.domain] {F : Fiber.{g,t} G} (e : F.Identification)
    (a : F.P₂.act.Equiv (D.ind π.representation))
    (a' : F.wP₂.act.Equiv (D.ind τ))
    (b : F.left.P₁.act.Equiv (E.ind (w.act π.representation)))
    (b' : F.right.P₁.act.Equiv (E.ind (w.act τ)))
    (left : ∀ f (ℓ : SmoothDual π.representation),
      ℓ.val (E.eval _ (b (F.left.reorder f)) 1) =
        c * ∫ q : w.domain, ℓ.val (D.eval _ (a f) (w.rep⁻¹ * (q.out : G))) ∂ν.map (StandardIntegral.chart w))
    (right : ∀ f (ℓ : SmoothDual τ),
      ℓ.val (E.eval _ (b' (F.right.reorder f)) 1) =
        c * ∫ q : w.domain, ℓ.val (D.eval _ (a' f) (w.rep⁻¹ * (q.out : G))) ∂ν.map (StandardIntegral.chart w))
    (two : ∀ f, D.eval _ (a (e.atTwo f)) 1 = Φ (D.eval _ (a' f) 1))
    (one : ∀ f, E.eval _ (b (e.atOne f)) 1 = Φ (E.eval _ (b' f) 1)) :
    (matched (w := w) B m closed τ smooth Φ c hc).Tests e a :=
  MatchedReorder.ofCoefficients (matched (w := w) B m closed τ smooth Φ c hc) e a closed
    a' b b' left right two one

end Matched

end ReorderDomain
end Langlands.Endoscopy.CoTempered.MainDiagram
