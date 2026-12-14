import Langlands.Covering.KazhdanPatterson.KPRankTwoPolynomialTrace
import Langlands.BaseChange.TraceDistributionHaarScaling

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Langlands.Global Langlands.Automorphic
open Langlands.HarmonicAnalysis

section Product

variable {V : Type} [Fintype V] {G : V → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    [∀ v, LocallyCompactSpace (G v)]
    (μ ν : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)] [∀ v, IsHaarMeasure (ν v)]

/-- The factor taking the product character for `ν` to the product character for `μ`. -/
def kpTraceHaarRatio : ℂ := ∏ v, (haarScalarFactor (μ v) (ν v) : ℂ)

omit [∀ v, LocallyCompactSpace (G v)] in
theorem kpTraceHaarRatio_ne_zero : kpTraceHaarRatio μ ν ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure (μ v) (ν v)).ne'

variable [∀ v, T2Space (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, SecondCountableTopology (G v)]

theorem kpTraceHaarRatio_mul {U : V → Type} [∀ v, AddCommGroup (U v)] [∀ v, Module ℂ (U v)]
    (π : ∀ v, Representation ℂ (G v) (U v)) (hπ : ∀ v, IsAdmissible (π v))
    (f : ∀ v, SchwartzBruhat (G v)) :
    kpTraceHaarRatio μ ν * ∏ v, Character.distribution (ν v) (π v) (hπ v) (f v) =
      ∏ v, Character.distribution (μ v) (π v) (hπ v) (f v) := by
  rw [kpTraceHaarRatio, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← BaseChange.distribution_smul_measure]
  have aux (m : Measure (G v)) [IsFiniteMeasureOnCompacts m] [IsMulLeftInvariant m]
      (he : μ v = m) : Character.distribution m (π v) (hπ v) (f v) =
        Character.distribution (μ v) (π v) (hπ v) (f v) := by
    subst m
    rfl
  exact aux _ (isMulLeftInvariant_eq_smul (μ v) (ν v))

end Product

/-- Rescale the old character products by incorporating their ratios to the new
ones into the weights. This leaves every discrepancy and its majorant unchanged. -/
theorem KPRankTwoPolynomialTrace.of_proportional {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {C : PositiveRankCuspidalClass K}
    {V : Finset (Global.FinitePlace K)} {I F G : Type}
    {pair : I → Global.FinitePlace K → Prop} {P : F → G → Prop}
    {p p' : I → G → ℂ} {q q' : F → ℂ}
    (h : KPRankTwoPolynomialTrace C V pair P p q)
    (r : I → ℂ) (s : ℂ) (hs : s ≠ 0)
    (hp : ∀ i g, r i * p' i g = p i g) (hq : ∀ f, s * q' f = q f) :
    KPRankTwoPolynomialTrace C V pair P p' q' := by
  obtain ⟨J, w, x, t, ht, hx, hpairs, hj, b, a, hb, H⟩ := h
  refine ⟨J, w, x, t, ht, hx, hpairs, hj, b * s, fun i => a i * r i, mul_ne_zero hb hs, ?_⟩
  intro f g hfg
  obtain ⟨z, hz⟩ := H f g hfg
  refine ⟨z, ?_⟩
  intro T R
  simp only [mul_assoc, hp, hq]
  exact hz T R

/-- The linear and covering Haar families at the test places can be changed
independently when the matching predicate is kept fixed. -/
theorem KPRankTwoPolynomialTrace.changeHaar {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {C : PositiveRankCuspidalClass K}
    {V : Finset (Global.FinitePlace K)} {I : Type} {pair : I → Global.FinitePlace K → Prop}
    {G L : V → Type} [∀ v, Group (G v)] [∀ v, Group (L v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, TopologicalSpace (L v)] [∀ v, IsTopologicalGroup (L v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    [∀ v, MeasurableSpace (L v)] [∀ v, BorelSpace (L v)]
    [∀ v, LocallyCompactSpace (G v)] [∀ v, LocallyCompactSpace (L v)]
    [∀ v, T2Space (G v)] [∀ v, T2Space (L v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, TotallyDisconnectedSpace (L v)]
    [∀ v, SecondCountableTopology (G v)] [∀ v, SecondCountableTopology (L v)]
    {P : (∀ v, SchwartzBruhat (L v)) → (∀ v, SchwartzBruhat (G v)) → Prop}
    {U : I → V → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {W : V → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    {π : ∀ i v, Representation ℂ (G v) (U i v)} {hπ : ∀ i v, IsAdmissible (π i v)}
    {τ : ∀ v, Representation ℂ (L v) (W v)} {hτ : ∀ v, IsAdmissible (τ v)}
    {μ : ∀ v, Measure (G v)} [∀ v, IsHaarMeasure (μ v)]
    {m : ∀ v, Measure (L v)} [∀ v, IsHaarMeasure (m v)]
    (h : KPRankTwoPolynomialTrace C V pair P
      (fun i ft => ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (ft v))
      (fun f => ∏ v, Character.distribution (m v) (τ v) (hτ v) (f v)))
    (ν : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (ν v)]
    (l : ∀ v, Measure (L v)) [∀ v, IsHaarMeasure (l v)] :
    KPRankTwoPolynomialTrace C V pair P
      (fun i ft => ∏ v, Character.distribution (ν v) (π i v) (hπ i v) (ft v))
      (fun f => ∏ v, Character.distribution (l v) (τ v) (hτ v) (f v)) :=
  h.of_proportional (fun _ => kpTraceHaarRatio μ ν) (kpTraceHaarRatio m l)
    (kpTraceHaarRatio_ne_zero m l) (fun i => kpTraceHaarRatio_mul μ ν (π i) (hπ i))
    (kpTraceHaarRatio_mul m l τ hτ)

end Langlands.KazhdanPatterson
