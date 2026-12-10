import Langlands.BaseChange.Unitary.RegularUnitCorrespondence
import Langlands.BaseChange.Unitary.RegularUnitOrbitalComparison

/-! # The unramified unitary regular unit fundamental lemma -/

noncomputable section

set_option autoImplicit false

open Langlands.TraceFormula
open MeasureTheory
open scoped BigOperators

namespace Langlands.BaseChange.Unitary

universe u v

local instance {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n) : MeasurableSpace D.H := borel _
local instance {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n) : BorelSpace D.H := ⟨rfl⟩

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private theorem sum_eq_sum_subtype_of_zero {I : Type*} [Fintype I] (p : I → Prop)
    [DecidablePred p] (f : I → ℂ) (h : ∀ i, ¬ p i → f i = 0) :
    (∑ i, f i) = ∑ i : {i // p i}, f i.val := by
  calc
    _ = ∑ i ∈ Finset.univ.filter p, f i := by
      symm
      exact Finset.sum_filter_of_ne (fun i _ hf => by
        by_contra hp
        exact hf (h i hp))
    _ = _ := by rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

set_option maxHeartbeats 1000000 in
/-- Kottwitz's unit fundamental lemma for an unramified unitary datum at a
regular semisimple reference element. -/
theorem unramifiedUnitaryRegularUnitFundamentalLemma :
    UnramifiedUnitaryRegularUnitFundamentalLemma.{u, v} := by
  intro n D γ hγ
  classical
  dsimp only
  let := D.finite_selfAdjointSquareClasses γ hγ
  refine ⟨UnramifiedUnitaryDatum.ordinaryRegularRepresentatives γ hγ,
    UnramifiedUnitaryDatum.twistedRegularRepresentatives γ hγ, ?_⟩
  intro rG rH mG mH hmGhaar hmHhaar _ _ hmG hmH oG oH ν _ hCG hCH
  let := hmGhaar
  let := hmHhaar
  let order := Finite.equivFin D.W
  let : LinearOrder D.W := LinearOrder.lift' order order.injective
  let θG := MonoidHom.id D.G
  let θH := D.twist.toMonoidHom
  let fG := (D.KG.subgroup : Set D.G).indicator (fun _ => (1 : ℂ))
  let fH := (D.KH.subgroup : Set D.H).indicator (fun _ => (1 : ℂ))
  let SG (i : Fin rG.count) := Nonempty (twistedFixedCosets θG (rG.rep i).val D.KG.subgroup)
  let SH (j : Fin rH.count) := Nonempty (twistedFixedCosets θH (rH.rep j).val D.KH.subgroup)
  let I := {i // SG i}
  let J := {j // SH j}
  let IG (i : Fin rG.count) := Integrable (twistedOrbitFunction θG (rG.rep i).val fG)
    (oG.quotient (rG.rep i))
  let IH (j : Fin rH.count) := Integrable (twistedOrbitFunction θH (rH.rep j).val fH)
    (oH.quotient (rH.rep j))
  let OG (i : Fin rG.count) := twistedOrbitalIntegral θG (rG.rep i).val (oG.quotient (rG.rep i)) fG
  let OH (j : Fin rH.count) := twistedOrbitalIntegral θH (rH.rep j).val (oH.quotient (rH.rep j)) fH
  obtain ⟨e, he⟩ : ∃ e : I ≃ J, _ := D.supportedRegularRepresentativesEquiv γ rG rH
  have hGint (i : Fin rG.count) : IG i := by
    obtain ⟨h, hh⟩ := (rG.rep i).property
    have hreg : D.IsRegularSemisimple (rG.rep i).val.val := by
      rw [← hh]
      exact D.isRegularSemisimple_conj hγ h
    exact D.integrable_ordinaryUnit (rG.rep i) hreg mG hmG oG
  have hMatch (i : I) : (IG i.val ↔ IH (e i).val) ∧ OG i.val = OH (e i).val := by
    obtain ⟨c, hc⟩ := he i
    obtain ⟨hG, hx, hGμ⟩ := hCG i.val
    obtain ⟨hH, hδ, hHμ⟩ := hCH (e i).val
    exact D.compare_regularUnitOrbitalIntegrals hγ (rG.rep i.val) (rH.rep (e i).val) hc
      mG mH hmG hmH oG oH ν hx hδ hGμ hHμ
  have hGzero (i : Fin rG.count) (hi : ¬ SG i) : OG i = 0 :=
    (unitVanishing_of_no_fixedCosets θG (rG.rep i).val D.KG.openSubgroup hi).2
      (oG.quotient (rG.rep i))
  have hHzero (j : Fin rH.count) (hj : ¬ SH j) :=
    unitVanishing_of_no_fixedCosets θH (rH.rep j).val D.KH.openSubgroup hj
  refine ⟨hGint, ?_, ?_⟩
  · intro j
    by_cases hj : SH j
    · obtain ⟨i, hi⟩ := e.surjective (⟨j, hj⟩ : J)
      change IH j
      have hij : (e i).val = j := congrArg Subtype.val hi
      rw [← hij]
      exact (hMatch i).1.mp (hGint i.val)
    · change IH j
      unfold IH
      have hz : twistedOrbitFunction θH (rH.rep j).val fH = 0 := (hHzero j hj).1
      rw [hz]
      exact integrable_zero _ ℂ _
  · change (∑ i, OG i) = ∑ j, OH j
    calc
      _ = ∑ i : I, OG i.val := sum_eq_sum_subtype_of_zero SG OG hGzero
      _ = ∑ i : I, OH (e i).val := Finset.sum_congr rfl fun i _ => (hMatch i).2
      _ = ∑ j : J, OH j.val := Equiv.sum_comp e (fun j : J => OH j.val)
      _ = _ := (sum_eq_sum_subtype_of_zero SH OH
        (fun j hj => (hHzero j hj).2 (oH.quotient (rH.rep j)))).symm

end Langlands.BaseChange.Unitary
