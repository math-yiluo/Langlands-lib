import Langlands.Global.HermitianLevelApproximation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Recovering sums of rational fibers from an adelic density -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory NumberField Filter Topology

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker

variable {r : ℕ}
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowQuotient ℚ r) := borel _
private local instance : BorelSpace (RowQuotient ℚ r) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ r) :=
  inferInstanceAs (T2Space (Fin 1 → Fin r → AdeleQuotient ℚ))
variable {I Z : Type*} [MeasurableSpace Z]
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩

local notation "ρ" => rectangleMeasure ℚ 1 r

/-- The weighted level distribution of a single test has a compact continuous
adelic density whose rational values are the specified fiber integrals. -/
def HasRowTestDensity (μ : Measure Z) (Q : Z → RowVector ℚ r) (ξ : I → Measure Z)
    (e : I ≃ RatRow ℚ r) (f : Z → ℂ) : Prop :=
  ∃ D : RowVector ℚ r → ℂ, Continuous D ∧ HasCompactSupport D ∧
    (∀ i, D (ratRow ℚ r (e i)) = ∫ z, f z ∂ξ i) ∧
    ∀ k : RowVector ℚ r → ℂ, Continuous k → (∫ z, f z * k (Q z) ∂μ) = ∫ v, D v * k v ∂ρ

variable {μ : Measure Z} {Q : Z → RowVector ℚ r} {ξ : I → Measure Z}
    {e : I ≃ RatRow ℚ r} {f : Z → ℂ}

theorem HasRowTestDensity.summable (hd : HasRowTestDensity μ Q ξ e f) :
    Summable (fun i => ∫ z, f z ∂ξ i) := by
  obtain ⟨D,hc,hs,hr,-⟩ := hd
  have h := summable_periodization ℚ r (rowDominated_of_compact hc hs) 0
  simpa only [Function.comp_def, add_zero, hr] using h.comp_injective e.injective

/-- Periodize the density and unfold against the approximating kernel. -/
theorem HasRowTestDensity.tendsto {ι : Type*} {l : Filter ι} {k : ι → RowVector ℚ r → ℂ}
    (hd : HasRowTestDensity μ Q ξ e f) (hk : IsLevelApproximation l k) :
    Tendsto (fun i => ∫ z, f z * periodization ℚ r (k i) (Q z) ∂μ) l
      (𝓝 (∑' t, ∫ z, f z ∂ξ t)) := by
  obtain ⟨D,hc,hs,hr,hD⟩ := hd
  let d := quotientPeriodization ℚ r D hc (rowDominated_of_compact hc hs)
  have he : d (matrixQuotientMap 0) = ∑' t, ∫ z, f z ∂ξ t := by
    unfold d
    rw [quotientPeriodization_mk, periodization, ← e.tsum_eq]
    simp only [add_zero,hr]
  rw [← he]
  refine (hk.tendsto d).congr' (Eventually.of_forall fun i => ?_)
  obtain ⟨hki,hsi,-⟩ := hk.1 i
  let g := quotientPeriodization ℚ r (k i) hki (rowDominated_of_compact hki hsi)
  dsimp only
  rw [hD _ (continuous_periodization ℚ r hki (rowDominated_of_compact hki hsi)),
    ← integral_weighted_periodization d _ hki hsi]
  calc
    _ = ∫ y, g y * d y ∂matrixQuotientHaar ℚ 1 r :=
      integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
    _ = _ := by
      rw [show (∫ y, g y * d y ∂matrixQuotientHaar ℚ 1 r) = _ from
        integral_weighted_periodization g D hc hs]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      dsimp only [g]
      rw [quotientPeriodization_mk, mul_comm]

/-- Apply the density argument also to the norm to justify integration
against the countable sum of scaled fiber measures. -/
theorem HasRowTestDensity.tendsto_sum [Countable I]
    {ι : Type*} {l : Filter ι} {k : ι → RowVector ℚ r → ℂ}
    (hd : HasRowTestDensity μ Q ξ e f) (hn : HasRowTestDensity μ Q ξ e (fun z => ‖f z‖))
    (hi : ∀ i, Integrable f (ξ i)) (hk : IsLevelApproximation l k) {m : ℝ} (hm : 0 ≤ m) :
    let η := Measure.sum fun i => ENNReal.ofReal m • ξ i
    Integrable f η ∧ Tendsto (fun i => (m : ℂ) * ∫ z, f z * periodization ℚ r (k i) (Q z) ∂μ) l
      (𝓝 (∫ z, f z ∂η)) := by
  have hn' : Summable (fun i => ∫ z, ‖f z‖ ∂ξ i) := by
    apply Complex.summable_ofReal.mp
    simpa only [integral_complex_ofReal] using hn.summable
  have hsum : Integrable f (Measure.sum fun i => ENNReal.ofReal m • ξ i) := by
    apply integrable_sum_measure (fun i => (hi i).smul_measure ENNReal.ofReal_ne_top)
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal hm, smul_eq_mul] using hn'.mul_left m
  refine ⟨hsum, ?_⟩
  rw [integral_sum_measure hsum]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal hm, Complex.real_smul, tsum_mul_left]
  exact (hd.tendsto hk).const_mul _

end Langlands.Global.WeilSiegel
