import Langlands.Covering.KazhdanPatterson.KPSelectedEulerRectangle
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.ArchimedeanPowerIndex
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.FinitePlacePowerIndex

/-! # Partition of the selected product by power-class tails -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Function MeasureTheory Set ValuativeRel
open GlobalClassFieldTheory.ClassFieldAxiom
open Langlands.GaloisCohomology (UnitsModPow unitsPow)
open Langlands.Global Langlands.Global.CompletionPadic
open Langlands.Global.RankinSelbergGlobal.RectangleTate
open scoped Classical

attribute [local instance] completionMeasurableSpace completionBorelSpace completionSecondCountable

universe u

variable {K : Type u} [Field K] [NumberField K] (S : Finset (FinitePlace K))

local notation "I" => KPSelectedProductIndex S
local notation "F" => KPSelectedProductCompletion S

/-- At each selected place choose the unit ball or a class of nonzero elements
modulo powers, restricted to norms greater than one. -/
abbrev KPSelectedCutChoice (n : ℕ) := ∀ j : I, Option (UnitsModPow (F j) n)

/-- Representatives for the tail coordinates of a cut choice. -/
def kpSelectedCutRepresentatives {n : ℕ} (a : KPSelectedCutChoice S n) :
    ∀ j : I, Option (F j)ˣ :=
  fun j => (a j).map Quotient.out

theorem finite_kpSelectedLocalPowerClasses (n : ℕ+) (hζ : (primitiveRoots (n : ℕ) K).Nonempty)
    (j : I) : Finite (UnitsModPow (F j) n) := by
  apply Nat.finite_of_card_ne_zero
  rcases j with w | v
  · change Nat.card (w.Completionˣ ⧸ (powMonoidHom (n : ℕ) : w.Completionˣ →* _).range) ≠ 0
    rw [card_infinitePlace_nthPowerQuotient n w]
    split <;> decide
  · change Nat.card ((FiniteCompletion K v.1)ˣ ⧸
      (powMonoidHom (n : ℕ) : (FiniteCompletion K v.1)ˣ →* _).range) ≠ 0
    rw [card_finitePlace_nthPowerQuotient_eq_defect n hζ v.1]
    refine mul_ne_zero n.ne_zero (mul_ne_zero n.ne_zero ?_)
    let ν : Valuation (FiniteCompletion K v.1) (WithZero (Multiplicative ℤ)) := Valued.v
    let L := LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation ν
    exact pow_ne_zero _ L.residueCharacteristic_prime.ne_zero

theorem finite_kpSelectedCutChoice (n : ℕ+) (hζ : (primitiveRoots (n : ℕ) K).Nonempty) :
    Finite (KPSelectedCutChoice S n) := by
  have (j : I) := finite_kpSelectedLocalPowerClasses S n hζ j
  infer_instance

section Membership

variable {L : Type u} [NormedField L]

private theorem kpSelectedLocalCut_ne_zero {x : L} (hx : 1 < ‖x‖) : x ≠ 0 := by
  intro h
  rw [h, norm_zero] at hx
  exact not_lt_of_ge zero_le_one hx

private def kpSelectedLocalCutLabel (n : ℕ) (x : L) : Option (UnitsModPow L n) :=
  if hx : 1 < ‖x‖ then
    some (↑(Units.mk0 x (kpSelectedLocalCut_ne_zero hx)) : UnitsModPow L n)
  else none

private theorem mem_kpSelectedLocalCut_iff {n : ℕ} (x : L) (q : Option (UnitsModPow L n)) :
    x ∈ kpSelectedCutRegion n (q.map Quotient.out) ↔ kpSelectedLocalCutLabel n x = q := by
  by_cases hx : 1 < ‖x‖
  · let a : Lˣ := Units.mk0 x (kpSelectedLocalCut_ne_zero hx)
    have hnb : ¬ ‖x‖ ≤ 1 := not_le.mpr hx
    cases q with
    | none =>
      simp [kpSelectedLocalCutLabel, hx, kpSelectedCutRegion, Metric.mem_closedBall,
        dist_zero_right, hnb]
    | some q =>
      change x ∈ kpNormPowerTail n (Quotient.out q) ↔ _
      simp only [kpNormPowerTail, mem_inter_iff, mem_ofPred_eq, hx, true_and,
        kpSelectedLocalCutLabel, dite_eq_left, Option.some.injEq]
      change (a : L) ∈ powerClassSet n (Quotient.out q) ↔ (a : UnitsModPow L n) = q
      rw [units_mem_powerClassSet_iff, QuotientGroup.out_eq']
  · have hb : ‖x‖ ≤ 1 := le_of_not_gt hx
    cases q <;> simp [kpSelectedLocalCutLabel, kpSelectedCutRegion, kpNormPowerTail, hx, hb,
      Metric.mem_closedBall, dist_zero_right]

end Membership

private theorem mem_kpSelectedPartition_iff {n : ℕ}
    (q : KPSelectedCutChoice S n) (x : ∀ j : I, F j) :
    x ∈ kpSelectedCutRectangle S n (kpSelectedCutRepresentatives S q) ↔
      (fun j => kpSelectedLocalCutLabel n (x j)) = q := by
  rw [funext_iff]
  simp [kpSelectedCutRectangle, kpSelectedCutRepresentatives, mem_kpSelectedLocalCut_iff]

/-- The unit ball and all distinct power-class tails at each coordinate give a
finite measurable partition of the selected product. -/
def KPSelectedEulerPartitionStatement (ν : ∀ v : S, Measure (FiniteCompletion K v.1))
    [∀ v, (ν v).IsAddHaarMeasure] : Prop :=
  ∀ (n : ℕ+), (primitiveRoots (n : ℕ) K).Nonempty →
    (∀ v, ν v (v.1.adicCompletionIntegers K) = 1) →
    let R := fun q : KPSelectedCutChoice S n =>
      kpSelectedCutRectangle S n (kpSelectedCutRepresentatives S q)
    Finite (KPSelectedCutChoice S n) ∧ (∀ q, MeasurableSet (R q)) ∧
      Pairwise (Disjoint on R) ∧ (⋃ q, R q) = univ

theorem kpSelectedEulerPartition (ν : ∀ v : S, Measure (FiniteCompletion K v.1))
    [∀ v, (ν v).IsAddHaarMeasure] : KPSelectedEulerPartitionStatement S ν := by
  intro n hζ hν R
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  refine ⟨finite_kpSelectedCutChoice S n hζ, ?_, ?_, ?_⟩
  · intro q
    exact MeasurableSet.univ_pi fun j =>
      (kpSelectedEulerTail S ν n hζ hν j (kpSelectedCutRepresentatives S q j)).1
  · intro q q' hqq'
    apply disjoint_left.mpr
    intro x hq hq'
    exact hqq' (((mem_kpSelectedPartition_iff S q x).mp hq).symm.trans
      ((mem_kpSelectedPartition_iff S q' x).mp hq'))
  · refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨fun j => kpSelectedLocalCutLabel n (x j), ?_⟩
    exact (mem_kpSelectedPartition_iff S _ x).mpr rfl

end Langlands.KazhdanPatterson
