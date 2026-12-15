import Langlands.Covering.KazhdanPatterson.KPFixedCentreSquareClass
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFiniteSlices
import Langlands.Covering.KazhdanPatterson.KPDiscreteSquareSeparation

/-! # Spherical and square norm selection on a contracting ray -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Filter
open scoped Classical

/-- Put the source term of a ray comparison on the opposite side. -/
def kpSignedRay {I : Type} (b : Option I → ℂ) : Option I → ℂ
  | none => -b none
  | some i => b (some i)

private theorem unsigned {I : Type} {b : Option I → ℂ} (h : HasSum (kpSignedRay b) 0) :
    HasSum (fun i => b (some i)) (b none) := by
  let e : I ⊕ Unit ≃ Option I := (Equiv.optionEquivSumPUnit I).symm
  have h' := e.hasSum_iff.mpr h
  have hs := (h'.summable.comp_injective Sum.inl_injective).hasSum
  have he := (HasSum.sum (f := kpSignedRay b ∘ e) hs
    (hasSum_unique (kpSignedRay b ∘ e ∘ Sum.inr))).unique h'
  change (∑' i, b (some i)) + -b none = 0 at he
  rw [← sub_eq_add_neg, sub_eq_zero] at he
  rw [← he]
  exact hs

set_option maxHeartbeats 1300000 in
/-- Select an outside Hecke system and then a square norm function.
A class missing the source has sum zero. -/
theorem IsKPSquareSystem.select {I X W : Type} {q : Option I → X → ℂ}
    (hq : IsKPSquareSystem q) {b : Option I → ℂ}
    (h : ∀ t, KPDiscreteHeckeMoment W (fun i => kpSignedRay b i * q i t)) (j : Option I) :
    let d := fun i => if q i = q j then b i else 0
    HasSum (fun i => d (some i)) (d none) := by
  intro d
  apply unsigned (b := d)
  have hs := hq.hasSum (c := kpSignedRay b) (fun t => (h t).hasSum) j
  refine (hasSum_subtype_iff_indicator (s := {i | q i = q j}) (f := kpSignedRay b) |>.mp hs).congr_fun ?_
  intro i
  unfold d
  cases i with
  | none => by_cases hn : q none = q j <;> simp [Set.indicator, kpSignedRay, hn]
  | some i => simp [Set.indicator, kpSignedRay]

variable {I P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : Option I → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (tr : Option I → ℕ → ℂ) (A : Option I → Prop)

/-- Vanishing of outside spherical moments on all common square tests
beyond a threshold allowed to depend on the finite test tuple. -/
def HasKPSquareRayMoments (R : ∀ v, Set (G v)) {X : Type} (q : Option I → X → ℂ) : Prop :=
  IsKPSquareSystem q ∧ ∀ f : ∀ v, SchwartzBruhat (G v), (∀ v, Function.support (f v) ⊆ R v) →
    let b := fun i => if A i then ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v) else 0
    ∀ᶠ k in atTop, ∃ W : Type, ∀ t, KPDiscreteHeckeMoment W
      (fun i => kpSignedRay (fun l => b l * tr l k) i * q i t)

variable {μ π hπ tr A}

/-- The selected comparisons use the same square class for every finite
product test and all sufficiently large contraction parameters. -/
theorem HasKPSquareRayMoments.restricted {R : ∀ v, Set (G v)} {X : Type} {q : Option I → X → ℂ}
    (h : HasKPSquareRayMoments μ π hπ tr A R q) (j : Option I) :
    HasKPRestrictedRayComparison μ π hπ tr (fun i => A i ∧ q i = q j) R := by
  intro f hf
  filter_upwards [h.2 f hf] with k hk
  obtain ⟨W, hw⟩ := hk
  simpa only [ite_mul, zero_mul, ← ite_and, and_comm] using h.1.select hw j

end Langlands.KazhdanPatterson
