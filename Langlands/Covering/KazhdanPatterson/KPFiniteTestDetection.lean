import Langlands.Covering.KazhdanPatterson.KPFiniteTestProduct
import Langlands.TraceFormula.RestrictedTensor.TailProjection
import Langlands.TraceFormula.LowerArchimedeanPositivityOperators
set_option quotPrecheck false

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.Analysis.OperatorIdeals

variable {A : Type} [Group A] {S : Type} [Fintype S] [DecidableEq S]
  {G : S → Type} [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)]
  [∀ p, IsTopologicalGroup (G p)] [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
  [∀ p, SecondCountableTopology (G p)] (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : A →* (E →L[ℂ] E)) (j : ∀ p, G p →* A) (hn : ∀ a x, ‖π a x‖ = ‖x‖)
  (hc : ∀ p x, Continuous fun g => π (j p g) x)
variable [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)]
  [∀ p, TotallyDisconnectedSpace (G p)]

/-- The probability density of a compact open subgroup for the supplied Haar measure. -/
def kpCompactTest {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H]
    [TotallyDisconnectedSpace H] (m : Measure H) [m.IsHaarMeasure]
    (K : {K : OpenSubgroup H // IsCompact (K : Set H)}) : SchwartzBruhat H :=
  Hecke.HeckeAlgebra.toTestFunction m (Hecke.HeckeAlgebra.normalizedIndicator m K.val K.property)

local notation "K₀" => fun p => {K : OpenSubgroup (G p) // IsCompact (K : Set (G p))}
local notation "P" => fun p (K : (K₀) p) => heckeOperator (μ p) π (j p) hn (hc p) (kpCompactTest (μ p) K)

omit [Fintype S] [DecidableEq S] in
theorem kpCompactTest_projection (p : S) (K : (K₀) p) :
    (P) p K = fixedProjection ((π.comp (j p)).comp K.val.toSubgroup.subtype) := by
  have hm : MeasurableSet (K.val.toSubgroup : Set (G p)) := K.val.isOpen.measurableSet
  have hi : Integrable ((K.val.toSubgroup : Set (G p)).indicator fun _ => (1 : ℂ)) (μ p) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const K.property.measure_lt_top.ne)
  have he := integratedIsometricAction_indicator_subgroup (μ p) (π.comp (j p))
    (fun g x => hn _ x) (fun x => (hc p x).aestronglyMeasurable) K.val.toSubgroup hm hi
  have hne := Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero (μ p) K.val K.property
  ext x
  change (∫ g, ((↑((μ p).real (K.val : Set (G p))) : ℂ)⁻¹ *
    (K.val.toSubgroup : Set (G p)).indicator (fun _ => (1 : ℂ)) g) • (π.comp (j p)) g x ∂μ p) = _
  have h := congrArg (fun T : E →L[ℂ] E => T x) he
  simp only [Analysis.integratedIsometricAction_apply] at h
  simp_rw [mul_smul]
  rw [integral_smul, h, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul]
  erw [inv_mul_cancel₀ hne, one_smul]

omit [Fintype S] [DecidableEq S] in
private theorem exists_average_ne_zero (p : S) (x : E) (hx : x ≠ 0) :
    ∃ K : (K₀) p, (P) p K x ≠ 0 := by
  have hpos := norm_pos_iff.mpr hx
  obtain ⟨K, hK, h⟩ := exists_heckeOperator_normalizedIndicator_near (μ p) π (j p) hn (hc p) x
    (half_pos hpos)
  refine ⟨⟨K, hK⟩, fun he => ?_⟩
  change ‖(P) p ⟨K, hK⟩ x - x‖ ≤ ‖x‖ / 2 at h
  rw [he, zero_sub, norm_neg] at h
  exact (not_le_of_gt (half_lt_self hpos)) h

variable (hcomm : ∀ p q, p ≠ q → ∀ g h, π (j p g) ∘L π (j q h) = π (j q h) ∘L π (j p g))

omit [Fintype S] [DecidableEq S] in
include hcomm in
private theorem average_commute (K : ∀ p, (K₀) p) (p q : S) (hpq : p ≠ q) :
    Commute ((P) p (K p)) ((P) q (K q)) := by
  rw [kpCompactTest_projection, kpCompactTest_projection]
  exact fixedProjection_comm (fun _ x => hn _ x) (fun g h => hcomm p q hpq g.val h.val)


omit [Fintype S] in
private theorem exists_product_ne_zero (l : List S) (hl : l.Nodup) (x : E) (hx : x ≠ 0) :
    ∃ K : ∀ p, (K₀) p, (l.map fun p => (P) p (K p)).prod x ≠ 0 := by
  induction l with
  | nil => exact ⟨fun p => (exists_average_ne_zero μ π j hn hc p x hx).choose, hx⟩
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨K, hK⟩ := ih hl
    obtain ⟨U, hU⟩ := exists_average_ne_zero μ π j hn hc p _ hK
    refine ⟨Function.update K p U, ?_⟩
    have he : (l.map fun q => (P) q (Function.update K p U q)) = (l.map fun q => (P) q (K q)) := by
      refine List.map_congr_left fun q hq => ?_
      rw [Function.update_of_ne (show q ≠ p by rintro rfl; exact hp hq)]
    rw [List.map_cons, he, Function.update_self, List.prod_cons]
    exact hU

omit [Fintype S] [DecidableEq S] in
private theorem product_projection {D : Type} [Monoid D] [StarMul D]
    (P₁ : S → D) (hs : ∀ p, star (P₁ p) = P₁ p) (hi : ∀ p, P₁ p * P₁ p = P₁ p)
    (h : ∀ p q, p ≠ q → Commute (P₁ p) (P₁ q)) (l : List S) (hl : l.Nodup) :
    star (l.map P₁).prod * (l.map P₁).prod = (l.map P₁).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp hl
    have hc : Commute (P₁ p) (l.map P₁).prod := by
      refine Commute.list_prod_right _ _ fun y hy => ?_
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
      exact h p q (by rintro rfl; exact hp hq)
    rw [List.map_cons, List.prod_cons, star_mul, hs, mul_assoc, ← mul_assoc (P₁ p), hi,
      hc.eq, ← mul_assoc, ih hl]

include hcomm in
/-- A nonzero commuting operator is detected by the trace of its positive
square after averaging at the finite places. -/
theorem exists_kpFiniteTestProduct_trace_ne_zero
    (B : E →L[ℂ] E) (hB : ∀ p g, B ∘L π (j p g) = π (j p g) ∘L B) (hne : B ≠ 0)
    (ht : ∀ f, IsTraceClass (kpFiniteTestProduct μ π j hn hc f ∘L B)) :
    ∃ f, operatorTrace (kpFiniteTestProduct μ π j hn hc f ∘L (star B * B)) ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, B x ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  obtain ⟨K, hK⟩ := exists_product_ne_zero μ π j hn hc Finset.univ.toList
    (Finset.nodup_toList _) _ hx
  let f := fun p => kpCompactTest (μ p) (K p)
  let Q := kpFiniteTestProduct μ π j hn hc f
  have hQ : star Q * Q = Q := by
    refine product_projection (fun p => (P) p (K p)) ?_ ?_ (average_commute μ π j hn hc hcomm K)
      _ (Finset.nodup_toList _)
    · intro p
      rw [kpCompactTest_projection]
      exact isSelfAdjoint_starProjection _
    · intro p
      rw [kpCompactTest_projection]
      exact fixedProjection_idem _
  have hBQ : Commute B Q := by
    refine Commute.list_prod_right _ _ fun y hy => ?_
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
    exact integratedIsometricAction_comm (μ p) (π.comp (j p)) (fun g x => hn _ x)
      (fun x => (hc p x).aestronglyMeasurable) (f p) ((f p).integrable (μ p)) B (hB p)
  have hQ' : star Q = Q := by
    exact (show star Q * Q = star Q by simpa only [star_mul, star_star] using congrArg star hQ).symm.trans hQ
  have hne' : Q * B ≠ 0 := fun h => hK (show (Q * B) x = 0 by rw [h]; rfl)
  have h := TraceFormula.operatorTrace_star_mul_self_pow_ne_zero (Q * B) (ht f) hne' 0
  rw [pow_one, star_mul, mul_assoc, ← mul_assoc (star Q), hQ, ← mul_assoc,
    (show star B * Q = Q * star B from by simpa only [star_mul, hQ'] using congrArg star hBQ.eq.symm),
    mul_assoc] at h
  exact ⟨f, h⟩

end Langlands.KazhdanPatterson
