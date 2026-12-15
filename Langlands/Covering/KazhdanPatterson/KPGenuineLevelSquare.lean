import Langlands.Covering.KazhdanPatterson.KPAntiGenuineCompactTest
import Langlands.Covering.KazhdanPatterson.KPFiniteLevelKernel
import Langlands.TraceFormula.ArchimedeanCharacterKernels

/-! # Positive level tests on genuine representations -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open MeasureTheory Langlands.Analysis Langlands.HarmonicAnalysis
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.UnitaryOccurrence
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.TraceFormula.RestrictedTensor

variable {S : Type} {G : S → Type} [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)]
  [∀ p, IsTopologicalGroup (G p)] [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
  [∀ p, SecondCountableTopology (G p)] (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure]
  [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)] [∀ p, TotallyDisconnectedSpace (G p)]
  {A : Type} [Group A] [Fintype A] (ι : ∀ p, A →* G p) (ε : A →* ℂˣ)

local notation "L₀" => ∀ p, {L : OpenSubgroup (G p) // IsCompact (L : Set (G p))}

/-- Compact averages projected to the prescribed character at every selected place. -/
def kpAntiGenuineAverages (L : L₀) (p : S) : SchwartzBruhat (G p) :=
  kpAntiGenuineCompactTest (μ p) (ι p) ε (L p)

variable {H : Type} [Group H] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (π : H →* (E →L[ℂ] E)) (j : ∀ p, G p →* H)
  (hn : ∀ a x, ‖π a x‖ = ‖x‖) (hc : ∀ p x, Continuous fun g => π (j p g) x)
  (hg : ∀ p a x, π (j p (ι p a)) x = (ε a : ℂ) • x)
  (hd : ∀ p q, p ≠ q → ∀ a b, Commute (π (j p a)) (π (j q b)))

local notation "Y" => fun p L => heckeOperator (μ p) π (j p) hn (hc p)
  (kpAntiGenuineCompactTest (μ p) (ι p) ε L)
local notation "F" => kpAntiGenuineAverages μ ι ε
local notation "Q" => fun L => kpFiniteTests π j μ hn hc (F L)

include hg in
private theorem exists_average_product (l : List S) (hl : l.Nodup) (x : E) (hx : x ≠ 0) :
    ∃ L : L₀, (Q) L l x ≠ 0 := by
  classical
  have hnz := fun p => exists_kpAntiGenuineCompactTest_ne_zero (μ p) π (j p) hn (hc p) (ι p) ε (hg p)
  change ∃ L : L₀, (l.map fun p => (Y) p (L p)).prod x ≠ 0
  induction l with
  | nil => exact ⟨fun p => (hnz p x hx).choose, hx⟩
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨L, hL⟩ := ih hl
    obtain ⟨U, hU⟩ := hnz p _ hL
    refine ⟨Function.update L p U, ?_⟩
    have he : (l.map fun q => (Y) q (Function.update L p U q)) = (l.map fun q => (Y) q (L q)) := by
      refine List.map_congr_left fun q hq => ?_
      rw [Function.update_of_ne (show q ≠ p by rintro rfl; exact hp hq)]
    rw [List.map_cons, he, Function.update_self, List.prod_cons]
    exact hU

include hg hd in
private theorem average_product_projection (L : L₀) (l : List S) (hl : l.Nodup) :
    star ((Q) L l) * (Q) L l = (Q) L l := by
  let P := fun p => (Y) p (L p)
  have he (p : S) : P p = fixedProjection ((π.comp (j p)).comp (L p).val.toSubgroup.subtype) :=
    kpAntiGenuineCompactTest_projection (μ p) π (j p) hn (hc p) (ι p) ε (hg p) _
  have hs (p : S) : star (P p) = P p := by rw [he]; exact isSelfAdjoint_starProjection _
  have hi (p : S) : P p * P p = P p := by rw [he]; exact fixedProjection_idem _
  change star (l.map P).prod * (l.map P).prod = (l.map P).prod
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp hl
    have hpl : Commute (P p) (l.map P).prod := by
      refine Commute.list_prod_right _ _ fun y hy => ?_
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
      rw [he, he]
      exact fixedProjection_comm (fun _ x => hn _ x)
        (fun g h => hd p q (by rintro rfl; exact hp hq) g.val h.val)
    rw [List.map_cons, List.prod_cons, star_mul, hs, mul_assoc, ← mul_assoc (P p), hi,
      hpl.eq, ← mul_assoc, ih hl]

variable (U : Subgroup H)
  {K : Type} [Field K] [NumberField K] {r : ℕ}
  [MeasurableSpace (InfiniteAdelicGL K r)] [BorelSpace (InfiniteAdelicGL K r)]
  (m : Measure (InfiniteAdelicGL K r)) [m.IsHaarMeasure]
  (σ : InfiniteAdelicGL K r →* (E →L[ℂ] E)) (hσ : IsUnitaryRepresentation σ)
  (hU : ∀ a ∈ U, ∀ p b, Commute (π a) (π (j p b)))
  (hcomm : ∀ a b, Commute (σ a) (π b))

local notation "T" => fun L φ => kpLevelTestOperator π j U μ hn hc (F L) m σ hσ φ
local notation "W" => integratedKernel m σ hσ
local notation "R" => (fixedSpace π U).starProjection

include hg hd hU hcomm in
theorem kpGenuineLevelSquare (L : L₀) (φ : SmoothCompactKernel K r) (l : List S) (hl : l.Nodup) :
    (T) L (correlation m φ) l = star ((T) L φ l) * (T) L φ l := by
  let B := (Q) L l
  have hB : star B * B = B := average_product_projection μ ι ε π j hn hc hg hd L l hl
  have hBs : star B = B := by
    exact (show star B * B = star B by simpa only [star_mul, star_star] using congrArg star hB).symm.trans hB
  have hcB : Commute (W φ) B := kpFiniteTests_commute π j μ hn hc (F L) _
    (fun p b => kpIntegratedKernel_commute m σ hσ φ π hcomm (j p b)) l
  have hstar : star (W φ) * B = B * star (W φ) := by
    simpa only [star_mul, hBs] using congrArg star hcB.eq.symm
  have hr : R * (B * (W (correlation m φ) * R)) = B * (W (correlation m φ) * R) := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (kpLevelTestOperator_fixed π j U μ hn hc
      (F L) m σ hσ (correlation m φ) hU hcomm l x)
  have hs : star R = R := isSelfAdjoint_starProjection _
  change B * (W (correlation m φ) * R) = star (B * (W φ * R)) * (B * (W φ * R))
  rw [← hr, integrated_correlation m hσ (integratedKernel_isIntegratedOperator m σ hσ),
    star_mul, star_mul, hs, mul_assoc, ← mul_assoc (star B), hB]
  change R * (B * (star (W φ) * W φ * R)) = R * star (W φ) * (B * (W φ * R))
  rw [mul_assoc R, ← mul_assoc (star (W φ)) B, hstar]
  simp only [mul_assoc]

include hg in
theorem exists_kpGenuineLevel_nonzero (l : List S) (hl : l.Nodup) (x : E)
    (hx : x ≠ 0) (hfix : x ∈ fixedSpace π U) :
    ∃ (L : L₀) (φ : SmoothCompactKernel K r), (T) L φ l x ≠ 0 := by
  obtain ⟨φ,hφ⟩ := exists_integrated_ne_zero m hσ (integratedKernel_isIntegratedOperator m σ hσ) hx
  obtain ⟨L,hL⟩ := exists_average_product μ ι ε π j hn hc hg l hl _ hφ
  refine ⟨L,φ,?_⟩
  change (Q) L l (W φ (R x)) ≠ 0
  rwa [Submodule.starProjection_eq_self_iff.mpr hfix]

end Langlands.KazhdanPatterson
