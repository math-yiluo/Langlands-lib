import Langlands.Endoscopy.SL2Continuation
import Langlands.Endoscopy.SL2TestModel
import Langlands.Endoscopy.SL2FamilyProof
import Langlands.Endoscopy.SL2ChangeProof
import Langlands.LocalFactor.Abelian.TateLatticeZeta
import Langlands.BaseChange.WeylHaarScaling

/-! # The SL₂ intertwiner by compact subtraction -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open Langlands.GroupScheme.SplitExistence Filter
open scoped Topology NNReal

namespace Langlands.Endoscopy.SL2

universe u

section Generic

variable {K : Type u} [Field K] [TopologicalSpace K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K]

/-! ### Sections and families -/

theorem sectionValue_injective (χ : Quasicharacter K) (s : ℂ) :
    Function.Injective (sectionValue (χ := χ) (s := s)) := by
  intro v w h
  exact Subtype.ext (Subtype.ext h)

theorem IsSection.translate {χ : Quasicharacter K} {s : ℂ} {f : G K → ℂ}
    (hf : IsSection χ s f) (h : G K) : IsSection χ s (fun x => f (x * h)) := by
  obtain ⟨v, rfl⟩ := hf
  exact ⟨principalSeries χ s h v, rfl⟩

theorem IsSection.add {χ : Quasicharacter K} {s : ℂ} {f f' : G K → ℂ}
    (hf : IsSection χ s f) (hf' : IsSection χ s f') : IsSection χ s (f + f') := by
  obtain ⟨v, rfl⟩ := hf
  obtain ⟨w, rfl⟩ := hf'
  exact ⟨v + w, rfl⟩

theorem IsSection.smul {χ : Quasicharacter K} {s : ℂ} {f : G K → ℂ}
    (hf : IsSection χ s f) (c : ℂ) : IsSection χ s (c • f) := by
  obtain ⟨v, rfl⟩ := hf
  exact ⟨c • v, rfl⟩

theorem IsSection.sub {χ : Quasicharacter K} {s : ℂ} {f f' : G K → ℂ}
    (hf : IsSection χ s f) (hf' : IsSection χ s f') : IsSection χ s (f - f') := by
  obtain ⟨v, rfl⟩ := hf
  obtain ⟨w, rfl⟩ := hf'
  exact ⟨v - w, rfl⟩

theorem IsSection.covariant {χ : Quasicharacter K} {s : ℂ} {f : G K → ℂ}
    (hf : IsSection χ s f) (a : Kˣ) (b : K) (g : G K) :
    f (sl2Diag a * sl2Upper b * g) =
      (χ a : ℂ) * TateRecovery.absPower a (s + 1) * f g :=
  ((isSection_iff χ s f).mp hf).1 a b g

theorem IsSection.stabilizer {χ : Quasicharacter K} {s : ℂ} {f : G K → ℂ}
    (hf : IsSection χ s f) : ∃ L : OpenSubgroup (G K), ∀ (k : L) (g : G K), f (g * k.val) = f g :=
  ((isSection_iff χ s f).mp hf).2

theorem IsFamily.sub {χ : Quasicharacter K} {f f' : ℂ → G K → ℂ}
    (hf : IsFamily χ f) (hf' : IsFamily χ f') : IsFamily χ (fun s => f s - f' s) := by
  obtain ⟨hs, ha, L, hL⟩ := hf
  obtain ⟨hs', ha', L', hL'⟩ := hf'
  refine ⟨fun s => (hs s).sub (hs' s), fun g => (ha g).sub (ha' g), L ⊓ L', ?_⟩
  intro s k g
  simp only [Pi.sub_apply]
  rw [hL s ⟨k.val, k.property.1⟩ g, hL' s ⟨k.val, k.property.2⟩ g]

theorem IsFamily.const_smul {χ : Quasicharacter K} {f : ℂ → G K → ℂ} {c : ℂ → ℂ}
    (hc : AnalyticOnNhd ℂ c Set.univ) (hf : IsFamily χ f) :
    IsFamily χ (fun s => c s • f s) := by
  obtain ⟨hs, ha, L, hL⟩ := hf
  refine ⟨fun s => (hs s).smul (c s), fun g => hc.mul (ha g), L, ?_⟩
  intro s k g
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hL s k g]

/-! ### Change of variables on the open chart -/

omit [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem chart_mul_diag_upper (a : Kˣ) (b x : K) :
    chart x * (sl2Diag a * sl2Upper b) =
      sl2Diag a⁻¹ * sl2Upper 0 * chart ((↑(a⁻¹ * a⁻¹) : K) * x + b) := by
  apply Subtype.ext
  change ((chart x * (sl2Diag a * sl2Upper b) : G K) : Matrix (Fin 2) (Fin 2) K) = _
  simp only [Matrix.SpecialLinearGroup.coe_mul, chart_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diag, sl2Upper, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

theorem absPower_mul_absPower (a : Kˣ) (z w : ℂ) :
    TateRecovery.absPower a z * TateRecovery.absPower a w = TateRecovery.absPower a (z + w) := by
  unfold TateRecovery.absPower
  rw [← Complex.exp_add, add_mul]

theorem absPower_inv' (a : Kˣ) (z : ℂ) :
    TateRecovery.absPower a⁻¹ z = TateRecovery.absPower a (-z) := by
  unfold TateRecovery.absPower
  rw [Units.val_inv_eq_inv_val, map_inv₀, Real.log_inv, Complex.ofReal_neg, mul_neg, neg_mul]

theorem absPower_two (a : Kˣ) :
    (((LocalField.residueNormalizedAbsoluteValue K (↑(a⁻¹ * a⁻¹) : K))⁻¹ : ℝ) : ℂ) =
      TateRecovery.absPower a 2 := by
  have hpos : 0 < LocalField.residueNormalizedAbsoluteValue K (a : K) :=
    (AbsoluteValue.pos_iff _).mpr a.ne_zero
  unfold TateRecovery.absPower
  rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, ← mul_inv, inv_inv,
    show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, ← Complex.ofReal_exp,
    Real.exp_log hpos]
  push_cast
  ring

variable [MeasurableSpace K] [BorelSpace K]

theorem integral_comp_unit_mul (μ : Measure K) [μ.IsAddHaarMeasure] (c : Kˣ) (φ : K → ℂ) :
    ∫ x, φ ((c : K) * x) ∂μ =
      ((LocalField.residueNormalizedAbsoluteValue K (c : K))⁻¹ : ℝ) • ∫ x, φ x ∂μ := by
  have he : MeasurableEmbedding (fun x : K => (c : K) * x) :=
    (Homeomorph.mulLeft₀ (c : K) c.ne_zero).measurableEmbedding
  rw [← he.integral_map, BaseChange.map_mul_residueAbsolute K μ (c : K) c.ne_zero,
    integral_smul_nnreal_measure]
  rfl

/-- The open-chart integral transforms by `χ⁻¹(a)|a|^{1-s}` under the Borel subgroup,
by translation and the scaling `x ↦ a⁻² x`. -/
theorem intertwine_covariant (μ : AdditiveHaarMeasure K) {χ : Quasicharacter K} {s : ℂ}
    {f : G K → ℂ} (hf : IsSection χ s f) (a : Kˣ) (b : K) (g : G K) :
    intertwine μ f (sl2Diag a * sl2Upper b * g) =
      ((χ⁻¹ a : ℂˣ) : ℂ) * TateRecovery.absPower a (-s + 1) * intertwine μ f g := by
  unfold intertwine
  set c : Kˣ := a⁻¹ * a⁻¹
  have h1 : ∀ x, f (chart x * (sl2Diag a * sl2Upper b * g)) =
      (χ a⁻¹ : ℂ) * TateRecovery.absPower a⁻¹ (s + 1) * f (chart ((c : K) * x + b) * g) := by
    intro x
    rw [← mul_assoc, chart_mul_diag_upper, mul_assoc, hf.covariant]
  simp_rw [h1]
  rw [integral_const_mul]
  have h2 : ∫ x, f (chart ((c : K) * x + b) * g) ∂μ.measure =
      ((LocalField.residueNormalizedAbsoluteValue K (c : K))⁻¹ : ℝ) •
        ∫ y, f (chart y * g) ∂μ.measure := by
    rw [integral_comp_unit_mul μ.measure c (fun y => f (chart (y + b) * g)),
      integral_add_right_eq_self (fun y => f (chart y * g))]
  rw [h2, Complex.real_smul, absPower_two, absPower_inv', map_inv]
  have hχ : ((χ⁻¹ a : ℂˣ) : ℂ) = ((χ a)⁻¹ : ℂˣ) := rfl
  rw [hχ, ← mul_assoc, mul_assoc ((↑(χ a)⁻¹ : ℂ)), absPower_mul_absPower]
  ring_nf

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem integrable_of_mem (μ : AdditiveHaarMeasure K) {φ : K → ℂ}
    (hφ : φ ∈ schwartzBruhatSubmodule K) : Integrable φ μ.measure :=
  hφ.1.continuous.integrable_of_hasCompactSupport hφ.2

/-! ### Compact subtraction with abstract data -/

/-- Compact subtraction of `f g` times the open-chart restriction of `k`, with the
scalar `ℓ` in front of the integral and the correction constant `c`. -/
def subtraction (μ : AdditiveHaarMeasure K) (ℓ c : ℂ) (k f : G K → ℂ) (g : G K) : ℂ :=
  ℓ * (∫ x, f (chart x * g) - f g * k (chart x) ∂μ.measure) + f g * c

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] [BorelSpace K] in
theorem subtraction_translate (μ : AdditiveHaarMeasure K) (ℓ c : ℂ) (k f : G K → ℂ)
    (h g : G K) :
    subtraction μ ℓ c k (fun x => f (x * h)) g = subtraction μ ℓ c k f (g * h) := by
  simp only [subtraction, mul_assoc]

variable {χ : Quasicharacter K} {κ : ℂ → G K → ℂ}

omit [MeasurableSpace K] [BorelSpace K] in
/-- The difference is the chart restriction of a section vanishing at the identity. -/
theorem difference_mem (hfam : FamilyStatement K χ) (hκ : IsFamily χ κ)
    (hκ1 : ∀ s, κ s 1 = 1) {s : ℂ} {f : G K → ℂ} (hf : IsSection χ s f) (g : G K) :
    (fun x => f (chart x * g) - f g * κ s (chart x)) ∈ schwartzBruhatSubmodule K := by
  have hsec : IsSection χ s ((fun x => f (x * g)) - f g • κ s) :=
    (hf.translate g).sub ((hκ.1 s).smul (f g))
  have h1 : ((fun x => f (x * g)) - f g • κ s) 1 = 0 := by
    simp [hκ1]
  obtain ⟨φ, hφ⟩ := hfam.1 s _ hsec h1
  have he : (fun x => f (chart x * g) - f g * κ s (chart x)) = (φ : K → ℂ) := by
    funext x
    have hx := congrFun hφ (chart x)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx
    rw [hx, test_chart]
  rw [he]
  exact φ.2

theorem subtraction_add (μ : AdditiveHaarMeasure K) (hfam : FamilyStatement K χ)
    (hκ : IsFamily χ κ) (hκ1 : ∀ s, κ s 1 = 1) {s : ℂ} {f f' : G K → ℂ}
    (hf : IsSection χ s f) (hf' : IsSection χ s f') (ℓ c : ℂ) :
    subtraction μ ℓ c (κ s) (f + f') =
      subtraction μ ℓ c (κ s) f + subtraction μ ℓ c (κ s) f' := by
  funext g
  simp only [subtraction, Pi.add_apply]
  have e : (fun x => (f (chart x * g) + f' (chart x * g)) - (f g + f' g) * κ s (chart x)) =
      fun x => (f (chart x * g) - f g * κ s (chart x)) +
        (f' (chart x * g) - f' g * κ s (chart x)) := by
    funext x
    ring
  rw [e, integral_add (integrable_of_mem μ (difference_mem hfam hκ hκ1 hf g))
    (integrable_of_mem μ (difference_mem hfam hκ hκ1 hf' g))]
  ring

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] [BorelSpace K] in
theorem subtraction_smul (μ : AdditiveHaarMeasure K) (ℓ c a : ℂ) (k f : G K → ℂ) :
    subtraction μ ℓ c k (a • f) = a • subtraction μ ℓ c k f := by
  funext g
  simp only [subtraction, Pi.smul_apply, smul_eq_mul]
  have e : (fun x => a * f (chart x * g) - a * f g * k (chart x)) =
      fun x => a * (f (chart x * g) - f g * k (chart x)) := by
    funext x
    ring
  rw [e, integral_const_mul]
  ring

/-- Where the correction constant is `ℓ` times the integral of `k`, the subtraction is
`ℓ` times the original integral, which converges. -/
theorem integrable_chart (μ : AdditiveHaarMeasure K) (hfam : FamilyStatement K χ)
    (hκ : IsFamily χ κ) (hκ1 : ∀ s, κ s 1 = 1) {s : ℂ}
    (hint : Integrable (fun x => κ s (chart x)) μ.measure) {f : G K → ℂ}
    (hf : IsSection χ s f) (g : G K) :
    Integrable (fun x => f (chart x * g)) μ.measure := by
  have h := (integrable_of_mem μ (difference_mem hfam hκ hκ1 hf g)).add
    (hint.const_mul (f g))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  ring

theorem subtraction_eq (μ : AdditiveHaarMeasure K) (hfam : FamilyStatement K χ)
    (hκ : IsFamily χ κ) (hκ1 : ∀ s, κ s 1 = 1) {s ℓ c : ℂ}
    (hint : Integrable (fun x => κ s (chart x)) μ.measure)
    (hval : ℓ * ∫ x, κ s (chart x) ∂μ.measure = c) {f : G K → ℂ}
    (hf : IsSection χ s f) (g : G K) :
    subtraction μ ℓ c (κ s) f g = ℓ * intertwine μ f g := by
  unfold subtraction intertwine
  rw [integral_sub (integrable_chart μ hfam hκ hκ1 hint hf g) (hint.const_mul _),
    integral_const_mul, ← hval]
  ring

/-- On a holomorphic family the subtraction is entire: its integral is a finite
combination of the entire coefficients of a chart expansion. -/
theorem subtraction_analytic (μ : AdditiveHaarMeasure K) (hfam : FamilyStatement K χ)
    (hκ : IsFamily χ κ) (hκ1 : ∀ s, κ s 1 = 1) {ℓ : ℂ → ℂ}
    (hℓ : AnalyticOnNhd ℂ ℓ Set.univ) (c : ℂ) {f : ℂ → G K → ℂ} (hf : IsFamily χ f)
    (g : G K) :
    AnalyticOnNhd ℂ (fun s => subtraction μ (ℓ s) c (κ s) (f s) g) Set.univ := by
  have hd : IsFamily χ (fun s => (fun x => f s (x * g)) - f s g • κ s) :=
    (hfam.2.2.2.1 f hf g).sub (hκ.const_smul (hf.2.1 g))
  obtain ⟨n, φ, a, ha, hexp⟩ := hfam.2.2.2.2 _ hd (fun s => by simp [hκ1])
  have hint : ∀ s, ∫ x, f s (chart x * g) - f s g * κ s (chart x) ∂μ.measure =
      ∑ i, a i s * ∫ x, φ i x ∂μ.measure := by
    intro s
    have he : (fun x => f s (chart x * g) - f s g * κ s (chart x)) =
        fun x => ∑ i, a i s * φ i x := by
      funext x
      have hx := hexp s x
      simpa using hx
    rw [he, integral_finsetSum _ (fun i _ => (integrable_of_mem μ (φ i).2).const_mul _)]
    simp_rw [integral_const_mul]
  simp only [subtraction, hint]
  apply AnalyticOnNhd.add
  · refine hℓ.mul ?_
    have hs := Finset.analyticOnNhd_sum Finset.univ
      fun i _ => (ha i).mul (analyticOnNhd_const (v := ∫ x, φ i x ∂μ.measure))
    have e : (∑ i ∈ Finset.univ, fun s => a i s * ∫ x, φ i x ∂μ.measure) =
        fun s => ∑ i, a i s * ∫ x, φ i x ∂μ.measure := by
      funext s
      simp [Finset.sum_apply]
    rwa [e] at hs
  · exact (hf.2.1 g).mul analyticOnNhd_const

omit [MeasurableSpace K] [BorelSpace K] in
theorem absPower_analytic (a : Kˣ) :
    AnalyticOnNhd ℂ (fun s : ℂ => TateRecovery.absPower a (-s + 1)) Set.univ := by
  unfold TateRecovery.absPower
  exact ((analyticOnNhd_id.neg.add analyticOnNhd_const).mul analyticOnNhd_const).cexp

/-- The subtraction maps sections of `I(χ, s)` to sections of `I(χ⁻¹, -s)` for every
`s`: covariance holds on `Re s > 0` and extends by the identity theorem. -/
theorem subtraction_isSection (μ : AdditiveHaarMeasure K) (hfam : FamilyStatement K χ)
    (hκ : IsFamily χ κ) (hκ1 : ∀ s, κ s 1 = 1) {ℓ : ℂ → ℂ}
    (hℓ : AnalyticOnNhd ℂ ℓ Set.univ) (c : ℂ)
    (hpos : ∀ s : ℂ, 0 < s.re → Integrable (fun x => κ s (chart x)) μ.measure ∧
      ℓ s * ∫ x, κ s (chart x) ∂μ.measure = c)
    (s : ℂ) {f : G K → ℂ} (hf : IsSection χ s f) :
    IsSection χ⁻¹ (-s) (subtraction μ (ℓ s) c (κ s) f) := by
  rw [isSection_iff]
  constructor
  · intro a b g
    obtain ⟨F, hF, rfl⟩ := hfam.2.2.1 s f hf
    have h1 := subtraction_analytic μ hfam hκ hκ1 hℓ c hF (sl2Diag a * sl2Upper b * g)
    have h2 : AnalyticOnNhd ℂ (fun z => ((χ⁻¹ a : ℂˣ) : ℂ) * TateRecovery.absPower a (-z + 1) *
        subtraction μ (ℓ z) c (κ z) (F z) g) Set.univ :=
      (analyticOnNhd_const.mul (absPower_analytic a)).mul
        (subtraction_analytic μ hfam hκ hκ1 hℓ c hF g)
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have heq : (fun z => subtraction μ (ℓ z) c (κ z) (F z) (sl2Diag a * sl2Upper b * g)) =ᶠ[𝓝 1]
        (fun z => ((χ⁻¹ a : ℂˣ) : ℂ) * TateRecovery.absPower a (-z + 1) *
          subtraction μ (ℓ z) c (κ z) (F z) g) := by
      filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with z hz
      obtain ⟨hint, hval⟩ := hpos z hz
      rw [subtraction_eq μ hfam hκ hκ1 hint hval (hF.1 z),
        subtraction_eq μ hfam hκ hκ1 hint hval (hF.1 z), intertwine_covariant μ (hF.1 z)]
      ring
    exact h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ (Set.mem_univ 1) heq
      (Set.mem_univ s)
  · obtain ⟨L, hL⟩ := hf.stabilizer
    refine ⟨L, fun k g => ?_⟩
    rw [← subtraction_translate]
    congr 1
    funext x
    exact hL k x

omit [MeasurableSpace K] [BorelSpace K] in
/-- A linear, right-equivariant map from sections of `I(χ, s)` to sections of
`I(χ⁻¹, -s)` comes from a morphism of the principal series. -/
theorem realizes_of {s : ℂ} {J : (G K → ℂ) → G K → ℂ}
    (hsec : ∀ f, IsSection χ s f → IsSection χ⁻¹ (-s) (J f))
    (hadd : ∀ f f', IsSection χ s f → IsSection χ s f' → J (f + f') = J f + J f')
    (hsmul : ∀ (c : ℂ) f, IsSection χ s f → J (c • f) = c • J f)
    (htr : ∀ f h, IsSection χ s f → J (fun x => f (x * h)) = fun x => J f (x * h)) :
    RealizesIntertwiner χ s J := by
  choose A hA using fun v : Sections χ s => hsec (sectionValue v) ⟨v, rfl⟩
  refine ⟨⟨⟨⟨A, fun v w => ?_⟩, fun c v => ?_⟩, fun h => ?_⟩, hA⟩
  · apply sectionValue_injective
    rw [hA]
    change J (sectionValue v + sectionValue w) = sectionValue (A v) + sectionValue (A w)
    rw [hadd _ _ ⟨v, rfl⟩ ⟨w, rfl⟩, hA, hA]
  · apply sectionValue_injective
    rw [hA]
    change J (c • sectionValue v) = c • sectionValue (A v)
    rw [hsmul _ _ ⟨v, rfl⟩, hA]
  · apply LinearMap.ext
    intro v
    apply sectionValue_injective
    change sectionValue (A (principalSeries χ s h v)) =
      sectionValue (principalSeries χ⁻¹ (-s) h (A v))
    rw [hA]
    change J (fun x => sectionValue v (x * h)) = fun x => sectionValue (A v) (x * h)
    rw [htr _ _ ⟨v, rfl⟩, hA]

theorem subtraction_realizes (μ : AdditiveHaarMeasure K) (hfam : FamilyStatement K χ)
    (hκ : IsFamily χ κ) (hκ1 : ∀ s, κ s 1 = 1) {ℓ : ℂ → ℂ}
    (hℓ : AnalyticOnNhd ℂ ℓ Set.univ) (c : ℂ)
    (hpos : ∀ s : ℂ, 0 < s.re → Integrable (fun x => κ s (chart x)) μ.measure ∧
      ℓ s * ∫ x, κ s (chart x) ∂μ.measure = c) (s : ℂ) :
    RealizesIntertwiner χ s (subtraction μ (ℓ s) c (κ s)) := by
  refine realizes_of (fun f hf => subtraction_isSection μ hfam hκ hκ1 hℓ c hpos s hf)
    (fun f f' hf hf' => subtraction_add μ hfam hκ hκ1 hf hf' _ _)
    (fun a f _ => subtraction_smul μ _ _ a _ f) (fun f h _ => ?_)
  funext g
  exact subtraction_translate μ _ _ _ f h g

end Generic

/-! ### The p-adic data -/

/-- The statement, assuming the holomorphic-family results for every quasicharacter. -/
theorem continuation_of_family {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData)
    (hfam : letI := T.topology; letI := T.valuativeRel; letI := T.localField
      ∀ χ : Quasicharacter F.Carrier, FamilyStatement F.Carrier χ) :
    ContinuationStatement F T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  intro χ μ hχ
  let φ0 : SchwartzBruhat F.Carrier := Hecke.TestFunction.characteristic
    ⟨(T.isCompact_additiveLattice 0).isClosed, T.isOpen_additiveLattice 0⟩
    (T.isCompact_additiveLattice 0)
  let κ : ℂ → G F.Carrier → ℂ := fun s g => test χ s φ0 (g * chart 0)
  have hκ : IsFamily χ κ := (hfam χ).2.2.2.1 _ ((hfam χ).2.1 φ0) (chart 0)
  have hκ1 : ∀ s, κ s 1 = 1 := by
    intro s
    simp only [κ, one_mul, test_chart, φ0]
    exact Set.indicator_of_mem (zero_mem (T.additiveLattice 0)) _
  let A : ℂ := ∫ x in integralUnits T, characterExtension T χ x ∂μ.measure
  let c : ℂ := (χ (-1) : ℂ) * A
  have hℓ : AnalyticOnNhd ℂ (fun s => (lFactor T χ s)⁻¹) Set.univ := by
    unfold lFactor lFactorAt
    by_cases h0 : T.multiplicativeConductor χ = 0
    · simp only [ite_eq_left h0, inv_inv]
      unfold spectralVariable
      exact analyticOnNhd_const.sub (analyticOnNhd_const.mul
        ((analyticOnNhd_id.neg.mul analyticOnNhd_const).cexp))
    · simp only [ite_eq_right h0, inv_one]
      exact analyticOnNhd_const
  have hconv : ∀ s : ℂ, 0 < s.re → ConvergesAt T (uniformizerUnit T) χ s := by
    intro s hs
    rw [ConvergesAt, hχ, one_mul, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs)
      (Real.log_pos (by exact_mod_cast T.residueCardinality_gt_one))
  have hne : ∀ s : ℂ, 0 < s.re →
      1 - (χ (uniformizerUnit T) : ℂ) * spectralVariable T s ≠ 0 := by
    intro s hs h
    have h1 := (convergesAt_iff_norm_lt_one T (uniformizerUnit T) χ s).mp (hconv s hs)
    rw [← sub_eq_zero.mp h, norm_one] at h1
    exact lt_irrefl _ h1
  have hL : ∀ s : ℂ, 0 < s.re → lFactor T χ s ≠ 0 := by
    intro s hs
    unfold lFactor lFactorAt
    split_ifs
    · exact inv_ne_zero (hne s hs)
    · exact one_ne_zero
  have hpos : ∀ s : ℂ, 0 < s.re → Integrable (fun x => κ s (chart x)) μ.measure ∧
      (lFactor T χ s)⁻¹ * ∫ x, κ s (chart x) ∂μ.measure = c := by
    intro s hs
    obtain ⟨hi, -, he⟩ := changeOfVariables F T χ μ s hχ hs φ0 0
    refine ⟨hi, ?_⟩
    have htr : TateRecovery.translate φ0 0 =
        (T.additiveLattice 0 : Set F.Carrier).indicator (fun _ => (1 : ℂ)) := by
      funext x
      simp only [TateRecovery.translate, add_zero]
      rfl
    have hI : ∫ x, κ s (chart x) ∂μ.measure = intertwine μ (test χ s φ0) (chart 0) := rfl
    rw [hI, he, htr, zeta_additiveLattice T (uniformizerUnit T) (uniformizerUnit_ord T) χ μ
      (hconv s hs) 0, neg_zero, zpow_zero, mul_one]
    unfold lFactor lFactorAt
    by_cases h0 : T.multiplicativeConductor χ = 0
    · rw [ite_eq_left h0, inv_inv, mul_left_comm, mul_inv_cancel_left₀ (hne s hs)]
    · have hA := setIntegral_integralUnits_characterExtension T μ χ
        ((conductorAt_iff T χ _).mpr rfl)
      rw [ite_eq_right h0] at hA ⊢
      simp only [c, A, hA, mul_zero]
  have hreg : ∀ s f g, regularizedJ T χ μ s f g =
      subtraction μ (lFactor T χ s)⁻¹ c (κ s) f g := by
    intro s f g
    simp only [regularizedJ, subtraction, c, A, mul_assoc]
    rfl
  have hreg' : ∀ s, regularizedJ T χ μ s = subtraction μ (lFactor T χ s)⁻¹ c (κ s) :=
    fun s => funext fun f => funext fun g => hreg s f g
  have h1 : ∀ (s : ℂ) (f : G F.Carrier → ℂ), IsSection χ s f →
      (∀ g, (fun x => f (chart x * g) - f g * infinitySection T χ s (chart x)) ∈
        schwartzBruhatSubmodule F.Carrier) ∧
      (0 < s.re → lFactor T χ s ≠ 0 ∧
        (∀ g, Integrable (fun x => f (chart x * g)) μ.measure) ∧
        continuedJ T χ μ s f = intertwine μ f) := by
    intro s f hf
    refine ⟨fun g => difference_mem (hfam χ) hκ hκ1 hf g, fun hs => ?_⟩
    obtain ⟨hi, hv⟩ := hpos s hs
    refine ⟨hL s hs, fun g => integrable_chart μ (hfam χ) hκ hκ1 hi hf g, ?_⟩
    funext g
    rw [continuedJ, Pi.smul_apply, hreg, subtraction_eq μ (hfam χ) hκ hκ1 hi hv hf g,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hL s hs), one_mul]
  have h2 : ∀ s, RealizesIntertwiner χ s (regularizedJ T χ μ s) := by
    intro s
    rw [hreg']
    exact subtraction_realizes (ℓ := fun s => (lFactor T χ s)⁻¹) μ (hfam χ) hκ hκ1 hℓ c
      hpos s
  have h3 : ∀ s : ℂ, 0 < s.re → RealizesIntertwiner χ s (intertwine μ) := by
    intro s hs
    obtain ⟨B, hB⟩ := h2 s
    refine ⟨lFactor T χ s • B, fun v => ?_⟩
    rw [Representation.IntertwiningMap.smul_apply]
    change lFactor T χ s • sectionValue (B v) = _
    rw [hB]
    exact ((h1 s _ ⟨v, rfl⟩).2 hs).2.2
  refine ⟨h1, h2, h3, fun f hf => ⟨⟨fun z => ?_, fun g => ?_, ?_⟩, fun g => ?_⟩⟩
  · show IsSection χ⁻¹ z (regularizedJ T χ μ (-z) (f (-z)))
    rw [hreg']
    have h := subtraction_isSection (ℓ := fun s => (lFactor T χ s)⁻¹) μ (hfam χ) hκ hκ1 hℓ c
      hpos (-z) (hf.1 (-z))
    rw [neg_neg] at h
    exact h
  · have e : (fun z => regularizedJ T χ μ (-z) (f (-z)) g) =
        (fun s => subtraction μ (lFactor T χ s)⁻¹ c (κ s) (f s) g) ∘ Neg.neg := by
      funext z
      simp only [Function.comp, hreg]
    rw [e]
    exact (subtraction_analytic (ℓ := fun s => (lFactor T χ s)⁻¹) μ (hfam χ) hκ hκ1 hℓ c
      hf g).comp analyticOnNhd_id.neg (Set.mapsTo_univ _ _)
  · obtain ⟨L, hL'⟩ := hf.2.2
    refine ⟨L, fun z k g => ?_⟩
    show regularizedJ T χ μ (-z) (f (-z)) (g * k) = regularizedJ T χ μ (-z) (f (-z)) g
    rw [hreg, hreg, ← subtraction_translate]
    congr 1
    funext x
    exact hL' _ k x
  · have e : (fun s => continuedJ T χ μ s (f s) g) = fun s =>
        ((lFactor T χ s)⁻¹)⁻¹ * subtraction μ (lFactor T χ s)⁻¹ c (κ s) (f s) g := by
      funext s
      simp only [continuedJ, Pi.smul_apply, smul_eq_mul, inv_inv, hreg]
    rw [e]
    exact hℓ.meromorphicOn.inv.mul
      (subtraction_analytic (ℓ := fun s => (lFactor T χ s)⁻¹) μ (hfam χ) hκ hκ1 hℓ c
        hf g).meromorphicOn

/-- The compact subtraction formula continues the SL₂ intertwiner: `ContinuationStatement`
holds for every p-adic field with its topological data. -/
theorem continuation {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : ContinuationStatement F T :=
  continuation_of_family F T (by
    let := T.topology
    let := T.valuativeRel
    let := T.localField
    exact fun χ => family F.Carrier χ)

end Langlands.Endoscopy.SL2
