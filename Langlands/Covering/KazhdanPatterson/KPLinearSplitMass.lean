import Langlands.Covering.KazhdanPatterson.KPLinearSplitTest
import Langlands.Covering.KazhdanPatterson.KPLinearHeightMass

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Function
open scoped Classical Topology Real

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.ArchimedeanGL

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  (μ : Measure (InfiniteAdelicGL K n)) [μ.IsHaarMeasure]
  (D : KPArchFactors K n) (ψ : KPArchBump K n)

local notation "G" => InfiniteAdelicGL K n
local notation "Test" => SmoothCompactKernel K n

namespace KPArchBump

/-- The L¹ mass of a smooth nonnegative bump. -/
def mass (φ : KPArchBump K n) : ℝ := ∫ g, ‖φ.val.val.val g‖ ∂μ

theorem mass_pos (φ : KPArchBump K n) : 0 < φ.mass μ := by
  have hc := ArchimedeanGL.continuous K n φ.val.val
  exact integral_pos_of_integrable_nonneg_nonzero (x := 1) hc.norm
    (hc.integrable_of_hasCompactSupport φ.val.property).norm (fun _ => norm_nonneg _)
    (norm_ne_zero_iff.mpr φ.property.2)

end KPArchBump

namespace KPArchFactors

variable {X : Type*} [TopologicalSpace X] (b : X → InfiniteAdelicGL K n → ℂ)

/-- A fixed complementary bump does not prevent uniform concentration of the transform
relative to its L¹ scale when the coefficient sees only the first factor. -/
theorem exists_large_transform (hb : Continuous (uncurry b)) (h1 : ∀ x, b x 1 = 1)
    (hp : ∀ x g, b x g = b x (D.p g)) {s : Set X} (hs : IsCompact s) :
    ∃ φ : KPArchBump K n, ∀ x ∈ s, (D.bump φ ψ).mass μ / 2 ≤
      ‖kpArchTransform μ b (D.bump φ ψ).val x‖ := by
  let W := {p : X × G | 1/2 < (b p.1 p.2).re}
  have ho : IsOpen W := isOpen_lt continuous_const (Complex.continuous_re.comp hb)
  have hw : s ×ˢ ({1} : Set G) ⊆ W := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    change y = 1 at hy
    change 1/2 < (b x y).re
    norm_num [hy, h1]
  obtain ⟨V, U, -, hU, hV, hU1, hVU⟩ := generalized_tube_lemma hs isCompact_singleton ho hw
  obtain ⟨φ, hφ⟩ := exists_kpArchBump (hU.mem_nhds (hU1 (mem_singleton _)))
  let θ := D.bump φ ψ
  refine ⟨φ, fun x hx => ?_⟩
  have hc := ArchimedeanGL.continuous K n θ.val.val
  have hbx : Continuous (b x) := hb.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun g => θ.val.val.val g * b x g) μ :=
    (hc.mul hbx).integrable_of_hasCompactSupport (HasCompactSupport.mul_right θ.val.property)
  refine le_trans ?_ (Complex.re_le_norm _)
  change (∫ g, ‖θ.val.val.val g‖ ∂μ) / 2 ≤ (∫ g, θ.val.val.val g * b x g ∂μ).re
  rw [← integral_div]
  refine le_trans ?_ (integral_re hi).le
  refine integral_mono ((hc.integrable_of_hasCompactSupport θ.val.property).norm.div_const _) hi.re ?_
  intro g
  change ‖θ.val.val.val g‖ / 2 ≤ (θ.val.val.val g * b x g).re
  by_cases hg : θ.val.val.val g = 0
  · simp [hg]
  have hgp : φ.val.val.val (D.p g) ≠ 0 := left_ne_zero_of_mul
    (show φ.val.val.val (D.p g) * ψ.val.val.val (D.q g) ≠ 0 from hg)
  have hW : 1/2 < (b x (D.p g)).re := hVU (show (x, D.p g) ∈ V ×ˢ U from ⟨hV hx, hφ hgp⟩)
  rw [θ.property.1 g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hp x g, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hW.le (norm_nonneg _)

/-- Spectral mass relative to squared L¹ norm is unbounded even with the second bump fixed. -/
theorem spectralMass_unbounded [MeasurableSpace X] (ρ : Measure X) [T2Space X] [BorelSpace X]
    [IsLocallyFiniteMeasure ρ] (hb : Continuous (uncurry b)) (h1 : ∀ x, b x 1 = 1)
    (hp : ∀ x g, b x g = b x (D.p g))
    (hρ : ∀ B : ℝ, 0 < B → ∃ s : Set X, IsCompact s ∧ B < ρ.real s)
    (hi : ∀ φ : Test, Integrable (fun x => ‖kpArchTransform μ b φ x‖ ^ 2) ρ) (R : ℝ) (hR : 0 < R) :
    ∃ φ : KPArchBump K n, let θ := (D.bump φ ψ).val
      R * (∫ g, ‖θ.val.val g‖ ∂μ) ^ 2 < ‖kpArchSpectralMass μ b ρ θ‖ := by
  obtain ⟨s, hs, hmass⟩ := hρ (4 * R) (by positivity)
  obtain ⟨φ, hφ⟩ := D.exists_large_transform μ ψ b hb h1 hp hs
  let θ := (D.bump φ ψ).val
  let m := (D.bump φ ψ).mass μ
  have hm : 0 < m := (D.bump φ ψ).mass_pos μ
  have hl (x : X) (hx : x ∈ s) : (m / 2) ^ 2 ≤ ‖kpArchTransform μ b θ x‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hφ x hx) _
  refine ⟨φ, ?_⟩
  change R * m ^ 2 < ‖kpArchSpectralMass μ b ρ θ‖
  rw [kpArchSpectralMass, Complex.norm_real, Real.norm_eq_abs]
  calc
    R * m ^ 2 = 4 * R * (m / 2) ^ 2 := by ring
    _ < ρ.real s * (m / 2) ^ 2 := mul_lt_mul_of_pos_right hmass (by positivity)
    _ = ∫ _ in s, (m / 2) ^ 2 ∂ρ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in s, ‖kpArchTransform μ b θ x‖ ^ 2 ∂ρ :=
      setIntegral_mono_on (integrableOn_const hs.measure_lt_top.ne) (hi θ).integrableOn hs.measurableSet hl
    _ ≤ ∫ x, ‖kpArchTransform μ b θ x‖ ^ 2 ∂ρ :=
      setIntegral_le_integral (hi θ) (ae_of_all _ fun _ => sq_nonneg _)
    _ ≤ _ := le_abs_self _

/-- Height sections depending only on the first factor have unbounded relative mass
on product tests. The shift hypothesis gives square integrability via Plancherel. -/
theorem heightMass_unbounded [FirstCountableTopology X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    (k : X → G) (H : G → ℝ) (a : ℝ → G) (hk : Continuous k) (hH : Continuous H)
    (ha : Continuous a) (hs : ∀ t g, H (a t * g) = t + H g) (h0 : ∀ x, H (k x) = 0)
    (hp : ∀ x g, H (k x * g) = H (k x * D.p g)) (R : ℝ) (hR : 0 < R) :
    ∃ φ : KPArchBump K n, let θ := (D.bump φ ψ).val
      R * (∫ g, ‖θ.val.val g‖ ∂μ) ^ 2 <
        ‖kpArchSpectralMass μ (kpHeightSection k H) (ρ.prod volume) θ‖ := by
  refine D.spectralMass_unbounded μ ψ (kpHeightSection k H) (ρ.prod volume) ?_ ?_ ?_ ?_
    (fun φ => (kpHeightSection_plancherel μ k H a ρ hk hH ha hs φ).1) R hR
  · unfold kpHeightSection uncurry
    fun_prop
  · intro p
    simp [kpHeightSection, h0]
  · intro p g
    unfold kpHeightSection
    rw [hp p.1 g]
  · intro B hB
    refine ⟨univ ×ˢ Icc (0 : ℝ) (B + 1), isCompact_univ.prod isCompact_Icc, ?_⟩
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def,
      Real.volume_real_Icc_of_le (by positivity)]
    linarith

end KPArchFactors
end Langlands.KazhdanPatterson
