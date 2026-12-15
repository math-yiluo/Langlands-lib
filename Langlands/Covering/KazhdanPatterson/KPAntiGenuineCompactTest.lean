import Langlands.Covering.KazhdanPatterson.KPFiniteTestDetection
import Langlands.HarmonicAnalysis.Distribution.AntiGenuineProjection

/-! # Compact averages on a genuine Hilbert space -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson
open MeasureTheory Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.HarmonicAnalysis.Distribution Langlands.Analysis

variable {A G H : Type} [Group A] [Fintype A] [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : H →* (E →L[ℂ] E)) (j : G →* H) (hn : ∀ a x, ‖π a x‖ = ‖x‖)
  (hc : ∀ x, Continuous fun g => π (j g) x)
  (ι : A →* G) (ε : A →* ℂˣ) (hg : ∀ a x, π (j (ι a)) x = (ε a : ℂ) • x)

include hg in
theorem heckeOperator_antiGenuineProjection (f : SchwartzBruhat G) :
    heckeOperator μ π j hn hc (antiGenuineProjection ι ε f) = heckeOperator μ π j hn hc f := by
  ext x
  let F := fun g => f g • π (j g) x
  have hi : Integrable F μ := isometricActionIntegrand_integrable μ (π.comp j)
    (fun g => hn (j g)) (fun y => (hc y).aestronglyMeasurable) _ (f.integrable μ) x
  have he (g : G) : (antiGenuineProjection ι ε f) g • π (j g) x =
      (Fintype.card A : ℂ)⁻¹ • ∑ a : A, F (ι a * g) := by
    rw [antiGenuineProjection_apply, mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold F
    rw [map_mul, map_mul]
    change _ = f (ι a * g) • π (j (ι a)) (π (j g) x)
    rw [hg, smul_smul, mul_comm]
  rw [heckeOperator_apply, heckeOperator_apply]
  simp_rw [he]
  have hit (a : A) : Integrable (fun g => F (ι a * g)) μ :=
    (measurePreserving_mul_left μ (ι a)).integrable_comp_of_integrable hi
  rw [integral_smul, integral_finsetSum Finset.univ (fun a _ => hit a)]
  simp_rw [integral_mul_left_eq_self F]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀]
  exact_mod_cast (Fintype.card_ne_zero (α := A))

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- A normalized compact average projected to the inverse coefficient character. -/
def kpAntiGenuineCompactTest (L : {L : OpenSubgroup G // IsCompact (L : Set G)}) : SchwartzBruhat G :=
  antiGenuineProjection ι ε (kpCompactTest μ L)

omit [SecondCountableTopology G] in
theorem kpAntiGenuineCompactTest_covariant (L : {L : OpenSubgroup G // IsCompact (L : Set G)}) :
    IsAntiGenuine ι ε (kpAntiGenuineCompactTest μ ι ε L) :=
  isAntiGenuine_antiGenuineProjection ι ε _

include hg in
theorem kpAntiGenuineCompactTest_projection (L : {L : OpenSubgroup G // IsCompact (L : Set G)}) :
    heckeOperator μ π j hn hc (kpAntiGenuineCompactTest μ ι ε L) =
      fixedProjection ((π.comp j).comp L.val.toSubgroup.subtype) := by
  rw [kpAntiGenuineCompactTest, heckeOperator_antiGenuineProjection μ π j hn hc ι ε hg]
  exact kpCompactTest_projection (G := fun _ : Unit => G) (fun _ => μ) π (fun _ => j) hn
    (fun _ => hc) () L

include hg in
theorem exists_kpAntiGenuineCompactTest_ne_zero (x : E) (hx : x ≠ 0) :
    ∃ L, heckeOperator μ π j hn hc (kpAntiGenuineCompactTest μ ι ε L) x ≠ 0 := by
  have hpos := norm_pos_iff.mpr hx
  obtain ⟨L,hL,h⟩ := exists_heckeOperator_normalizedIndicator_near μ π j hn hc x (half_pos hpos)
  refine ⟨⟨L,hL⟩, ?_⟩
  rw [kpAntiGenuineCompactTest, heckeOperator_antiGenuineProjection μ π j hn hc ι ε hg]
  intro he
  change ‖heckeOperator μ π j hn hc (kpCompactTest μ ⟨L,hL⟩) x - x‖ ≤ ‖x‖ / 2 at h
  rw [he, zero_sub, norm_neg] at h
  exact (half_lt_self hpos).not_ge h

end Langlands.KazhdanPatterson
