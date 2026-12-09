import Langlands.Analysis.FundamentalDomainFibreAverage
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Unfolding sums over cosets and vanishing by fibre averages on fundamental domains

Let `Λ' ≤ Λ` be countable subgroups of a measurable group `H` with a left-invariant measure `μ`,
`D` a fundamental domain of `Λ` and `D'` a strict measurable fundamental domain of `Λ'`. If the
products `λ' · rep i` (`λ' ∈ Λ'`, `i ∈ ι`) enumerate `Λ` without repetition, then for a left
`Λ'`-invariant `Ψ`

`∫_D ∑_i Ψ(rep i · x) dμ = ∫_{D'} Ψ dμ`

(`setLIntegral_tsum_rep_eq` for `[0, ∞]`-valued and `setIntegral_tsum_rep_eq` for complex-valued
`Ψ`). The module also proves a complex form of the fibre average identity of
`Langlands.Analysis.FundamentalDomainFibreAverage`: a left `Λ`-invariant complex function whose
averages over a fundamental domain `C` of `Γ ≤ V` along `j : V →* H` all vanish has integral zero
over a strict fundamental domain of `Λ` (`setIntegral_eq_zero_of_fibreAverage_eq_zero`).

See the paired Markdown. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace Langlands.Analysis.FundamentalDomainUnfolding

section Unfolding

variable {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H]
  (μ : Measure H) [μ.IsMulLeftInvariant]
  (Λ Λ' : Subgroup H) [Countable Λ] [Countable Λ'] (hle : Λ' ≤ Λ)
  {D : Set H} (hD : IsFundamentalDomain Λ D μ)
  {D' : Set H} (hD'm : MeasurableSet D') (hD' : ∀ x : H, ∃! l : Λ', (l : H) * x ∈ D')
  {ι : Type*} (rep : ι → H) (hrep : ∀ i, rep i ∈ Λ)

/-- The products `λ' · rep i` as elements of `Λ`. -/
def repProduct (q : Λ' × ι) : Λ :=
  ⟨(q.1 : H) * rep q.2, Λ.mul_mem (hle q.1.2) (hrep q.2)⟩

/-- The unique element of `Λ'` carrying `rep i · x` into `D'`. -/
def foldIndex (x : H) (i : ι) : Λ' := (hD' (rep i * x)).choose

theorem foldIndex_mem (x : H) (i : ι) : ((foldIndex Λ' hD' rep x i : Λ') : H) * (rep i * x) ∈ D' :=
  (hD' (rep i * x)).choose_spec.1

theorem foldIndex_unique (x : H) (i : ι) {l : Λ'} (hl : (l : H) * (rep i * x) ∈ D') :
    l = foldIndex Λ' hD' rep x i :=
  (hD' (rep i * x)).choose_spec.2 l hl

include hD' in
/-- Pointwise unfolding of the orbit sum: when `(λ', i) ↦ λ' · rep i` enumerates `Λ`, the sum over
`Λ` of `1_{D'} Ψ` at `λ x` is the sum over `i` of `Ψ (rep i · x)`. -/
theorem tsum_indicator_eq {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (hbij : Bijective (repProduct Λ Λ' hle rep hrep)) (Ψ : H → M)
    (hΨ : ∀ l : Λ', ∀ x, Ψ ((l : H) * x) = Ψ x) (x : H) :
    ∑' l : Λ, D'.indicator Ψ ((l : H) * x) = ∑' i, Ψ (rep i * x) := by
  let e := Equiv.ofBijective _ hbij
  rw [← e.tsum_eq]
  let g : ι → Λ' × ι := fun i => (foldIndex Λ' hD' rep x i, i)
  have hg : Injective g := fun i i' h => congrArg Prod.snd h
  have hsupp : support (fun q : Λ' × ι => D'.indicator Ψ ((e q : H) * x)) ⊆ range g := by
    rintro ⟨l, i⟩ hq
    have hmem : (l : H) * rep i * x ∈ D' := by
      by_contra hn
      exact hq (indicator_of_notMem hn _)
    refine ⟨i, ?_⟩
    simp only [g, Prod.mk.injEq, and_true]
    exact (foldIndex_unique Λ' hD' rep x i (by rwa [← mul_assoc])).symm
  rw [← hg.tsum_eq hsupp]
  refine tsum_congr fun i => ?_
  have hmem := foldIndex_mem Λ' hD' rep x i
  change D'.indicator Ψ ((foldIndex Λ' hD' rep x i : H) * rep i * x) = Ψ (rep i * x)
  rw [mul_assoc, indicator_of_mem hmem, hΨ]

include hD hD'm hD' in
/-- **Unfolding**, for `[0, ∞]`-valued functions. -/
theorem setLIntegral_tsum_rep_eq (hbij : Bijective (repProduct Λ Λ' hle rep hrep)) {Ψ : H → ℝ≥0∞}
    (hΨm : Measurable Ψ) (hΨ : ∀ l : Λ', ∀ x, Ψ ((l : H) * x) = Ψ x) :
    ∫⁻ x in D, ∑' i, Ψ (rep i * x) ∂μ = ∫⁻ x in D', Ψ x ∂μ := by
  rw [← lintegral_indicator hD'm, hD.lintegral_eq_tsum'' (D'.indicator Ψ)]
  have hm : ∀ l : Λ, Measurable fun x : H => D'.indicator Ψ (l • x) := fun l =>
    (hΨm.indicator hD'm).comp (measurable_const_mul _)
  rw [← lintegral_tsum fun l => (hm l).aemeasurable]
  refine lintegral_congr fun x => ?_
  simp only [Subgroup.smul_def, smul_eq_mul]
  exact (tsum_indicator_eq Λ Λ' hle hD' rep hrep hbij Ψ hΨ x).symm

include hD hD'm hD' in
/-- **Unfolding**, for complex-valued functions whose sums converge absolutely in `L¹(D)`. The
function `Ψ` is then integrable on `D'`. -/
theorem setIntegral_tsum_rep_eq (hbij : Bijective (repProduct Λ Λ' hle rep hrep)) {Ψ : H → ℂ}
    (hΨm : Measurable Ψ) (hΨ : ∀ l : Λ', ∀ x, Ψ ((l : H) * x) = Ψ x)
    (hfin : ∫⁻ x in D, ∑' i, ‖Ψ (rep i * x)‖ₑ ∂μ < ∞) :
    IntegrableOn Ψ D' μ ∧ ∫ x in D, ∑' i, Ψ (rep i * x) ∂μ = ∫ x in D', Ψ x ∂μ := by
  have hnorm : ∫⁻ x in D', ‖Ψ x‖ₑ ∂μ = ∫⁻ x in D, ∑' i, ‖Ψ (rep i * x)‖ₑ ∂μ :=
    (setLIntegral_tsum_rep_eq μ Λ Λ' hle hD hD'm hD' rep hrep hbij hΨm.enorm
      fun l x => by rw [hΨ]).symm
  have hint : IntegrableOn Ψ D' μ :=
    ⟨hΨm.aestronglyMeasurable, by
      change ∫⁻ x in D', ‖Ψ x‖ₑ ∂μ < ∞
      rw [hnorm]
      exact hfin⟩
  refine ⟨hint, ?_⟩
  have hInt : Integrable (D'.indicator Ψ) μ := (integrable_indicator_iff hD'm).mpr hint
  rw [← integral_indicator hD'm, hD.integral_eq_tsum'' _ hInt]
  have hm : ∀ l : Λ, Measurable fun x : H => D'.indicator Ψ (l • x) := fun l =>
    (hΨm.indicator hD'm).comp (measurable_const_mul _)
  have hsum : ∑' l : Λ, ∫⁻ x in D, ‖D'.indicator Ψ (l • x)‖ₑ ∂μ ≠ ∞ := by
    rw [← hD.lintegral_eq_tsum'' (fun x => ‖D'.indicator Ψ x‖ₑ)]
    exact (hInt.hasFiniteIntegral).ne
  rw [← integral_tsum (fun l => (hm l).aestronglyMeasurable) hsum]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Subgroup.smul_def, smul_eq_mul]
  exact (tsum_indicator_eq Λ Λ' hle hD' rep hrep hbij Ψ hΨ x).symm

/-- The products `λ' · rep i` enumerate `Λ` when `Λ ⊇ Λ'` and `rep` are the images under an
injective homomorphism `f` of subgroups `S ⊇ T` and of elements `rep₀ i ∈ S` such that every
element of `S` is `t · rep₀ i` for a unique `t ∈ T` and a unique `i`. -/
theorem bijective_repProduct_map {G : Type*} [Group G] (f : G →* H) (hf : Injective f)
    {S T : Subgroup G} (hTS : T ≤ S) [Countable (S.map f)] [Countable (T.map f)]
    (rep₀ : ι → G) (hrep₀ : ∀ i, rep₀ i ∈ S)
    (hinj : ∀ (t t' : T) (i i' : ι), (t : G) * rep₀ i = t' * rep₀ i' → t = t' ∧ i = i')
    (hsurj : ∀ x ∈ S, ∃ t : T, ∃ i, (t : G) * rep₀ i = x) :
    Bijective (repProduct (S.map f) (T.map f) (Subgroup.map_mono hTS) (fun i => f (rep₀ i))
      (fun i => Subgroup.mem_map_of_mem f (hrep₀ i))) := by
  constructor
  · rintro ⟨⟨_, hl⟩, i⟩ ⟨⟨_, hl'⟩, i'⟩ hq
    obtain ⟨t, ht, rfl⟩ := Subgroup.mem_map.mp hl
    obtain ⟨t', ht', rfl⟩ := Subgroup.mem_map.mp hl'
    have h' : f (t * rep₀ i) = f (t' * rep₀ i') := by
      simpa only [repProduct, map_mul] using congrArg Subtype.val hq
    obtain ⟨htt, rfl⟩ := hinj ⟨t, ht⟩ ⟨t', ht'⟩ i i' (hf h')
    obtain rfl : t = t' := congrArg Subtype.val htt
    rfl
  · rintro ⟨_, hx⟩
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨t, i, hti⟩ := hsurj y hy
    refine ⟨(⟨f t, Subgroup.mem_map_of_mem f t.2⟩, i), Subtype.ext ?_⟩
    simp only [repProduct, ← map_mul, hti]

end Unfolding

section FibreAverage

variable {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
  {V : Type*} [Group V] [MeasurableSpace V] [MeasurableMul₂ V] [MeasurableInv V]
  (μ : Measure H) [μ.IsMulLeftInvariant] [SFinite μ]
  (Λ : Subgroup H) [Countable Λ] (D : Set H) (hDm : MeasurableSet D)
  (hD : ∀ x : H, ∃! l : Λ, (l : H) * x ∈ D)
  (j : V →* H) (hj : Measurable j) (hjinj : Injective j)
  (Γ : Subgroup V) (hΓ : ∀ v ∈ Γ, j v ∈ Λ)
  (cj : Λ → V → V) (hcj : ∀ l v, j (cj l v) = l * j v * (l : H)⁻¹)
  (hΓc : ∀ (l : Λ) (v : V), v ∈ Γ → cj l v ∈ Γ)
  (ν : Measure V) [ν.IsMulLeftInvariant] [ν.IsInvInvariant] [SFinite ν]
  (hcjm : ∀ l, MeasurePreserving (cj l) ν ν)
  (C : Set V) (hCm : MeasurableSet C) (hC : IsFundamentalDomain Γ C ν)

include hDm hD hj hjinj hΓ hcj hΓc hcjm hCm hC in
/-- The fibre average identity of `setLIntegral_fibreAverage` for a nonnegative real function,
as an identity of Bochner integrals over `D × C`. -/
theorem integral_prod_fibre_of_nonneg {u : H → ℝ} (hum : Measurable u) (hu0 : ∀ x, 0 ≤ u x)
    (huΛ : ∀ l : Λ, ∀ x, u ((l : H) * x) = u x) (hCtop : ν C ≠ ∞)
    (hfin : ∫⁻ g in D, ENNReal.ofReal (u g) ∂μ ≠ ∞) :
    Integrable (fun q : H × V => u (j q.2 * q.1)) ((μ.restrict D).prod (ν.restrict C)) ∧
      ∫ q, u (j q.2 * q.1) ∂((μ.restrict D).prod (ν.restrict C)) =
        (ν C).toReal * ∫ g in D, u g ∂μ := by
  have hqm : Measurable fun q : H × V => j q.2 * q.1 := (hj.comp measurable_snd).mul measurable_fst
  have hFm : Measurable fun q : H × V => u (j q.2 * q.1) := hum.comp hqm
  have hfib := Langlands.Analysis.FibreAverage.setLIntegral_fibreAverage μ Λ D hDm hD j hj hjinj Γ
    hΓ cj hcj hΓc ν hcjm C hCm hC (F := fun x => ENNReal.ofReal (u x)) hum.ennreal_ofReal
    (fun l x => by rw [huΛ])
  have hlin : ∫⁻ q, ENNReal.ofReal (u (j q.2 * q.1)) ∂((μ.restrict D).prod (ν.restrict C)) =
      ν C * ∫⁻ g in D, ENNReal.ofReal (u g) ∂μ := by
    rw [lintegral_prod _ hFm.ennreal_ofReal.aemeasurable]
    exact hfib
  have hfin' :
      ∫⁻ q, ENNReal.ofReal (u (j q.2 * q.1)) ∂((μ.restrict D).prod (ν.restrict C)) ≠ ∞ := by
    rw [hlin]
    exact ENNReal.mul_ne_top hCtop hfin
  have hint :
      Integrable (fun q : H × V => u (j q.2 * q.1)) ((μ.restrict D).prod (ν.restrict C)) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    change ∫⁻ q, ‖u (j q.2 * q.1)‖ₑ ∂((μ.restrict D).prod (ν.restrict C)) < ∞
    have : ∀ q : H × V, ‖u (j q.2 * q.1)‖ₑ = ENNReal.ofReal (u (j q.2 * q.1)) := fun q =>
      Real.enorm_eq_ofReal (hu0 _)
    simp_rw [this]
    exact lt_top_iff_ne_top.mpr hfin'
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => hu0 _)
      hFm.aestronglyMeasurable, hlin, ENNReal.toReal_mul,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => hu0 _)
      hum.aestronglyMeasurable]

include hDm hD hj hjinj hΓ hcj hΓc hcjm hCm hC in
/-- The fibre average identity for an integrable real function, as an identity of Bochner
integrals over `D × C`. -/
theorem integral_prod_fibre {u : H → ℝ} (hum : Measurable u)
    (huΛ : ∀ l : Λ, ∀ x, u ((l : H) * x) = u x) (hCtop : ν C ≠ ∞) (hint : IntegrableOn u D μ) :
    Integrable (fun q : H × V => u (j q.2 * q.1)) ((μ.restrict D).prod (ν.restrict C)) ∧
      ∫ q, u (j q.2 * q.1) ∂((μ.restrict D).prod (ν.restrict C)) =
        (ν C).toReal * ∫ g in D, u g ∂μ := by
  have hpos := integral_prod_fibre_of_nonneg μ Λ D hDm hD j hj hjinj Γ hΓ cj hcj hΓc ν hcjm C hCm
    hC (u := fun x => max (u x) 0) (hum.max measurable_const) (fun x => le_max_right _ _)
    (fun l x => by simp only [huΛ]) hCtop (by
      refine (lt_of_le_of_lt (lintegral_mono fun g => ?_) hint.2).ne
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by
        rw [Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _)))
  have hneg := integral_prod_fibre_of_nonneg μ Λ D hDm hD j hj hjinj Γ hΓ cj hcj hΓc ν hcjm C hCm
    hC (u := fun x => max (-u x) 0) (hum.neg.max measurable_const) (fun x => le_max_right _ _)
    (fun l x => by simp only [huΛ]) hCtop (by
      refine (lt_of_le_of_lt (lintegral_mono fun g => ?_) hint.2).ne
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by
        rw [Real.norm_eq_abs]
        exact max_le (neg_le_abs _) (abs_nonneg _)))
  have hsplit : ∀ x, u x = max (u x) 0 - max (-u x) 0 := fun x => by
    rcases le_total 0 (u x) with h | h
    · simp [h]
    · simp [h]
  have hInt :
      Integrable (fun q : H × V => u (j q.2 * q.1)) ((μ.restrict D).prod (ν.restrict C)) := by
    have := hpos.1.sub hneg.1
    refine this.congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.sub_apply]
    exact (hsplit _).symm
  refine ⟨hInt, ?_⟩
  have hposD : IntegrableOn (fun x => max (u x) 0) D μ := hint.pos_part
  have hnegD : IntegrableOn (fun x => max (-u x) 0) D μ := hint.neg_part
  calc ∫ q, u (j q.2 * q.1) ∂((μ.restrict D).prod (ν.restrict C))
      = ∫ q, (max (u (j q.2 * q.1)) 0 - max (-u (j q.2 * q.1)) 0)
          ∂((μ.restrict D).prod (ν.restrict C)) :=
        integral_congr_ae (Eventually.of_forall fun q => hsplit _)
    _ = (ν C).toReal * ∫ g in D, max (u g) 0 ∂μ - (ν C).toReal * ∫ g in D, max (-u g) 0 ∂μ := by
        rw [integral_sub hpos.1 hneg.1, hpos.2, hneg.2]
    _ = (ν C).toReal * ∫ g in D, u g ∂μ := by
        rw [← mul_sub, ← integral_sub hposD hnegD]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun x => (hsplit x).symm)

include hDm hD hj hjinj hΓ hcj hΓc hcjm hCm hC in
/-- **Vanishing by fibre averages.** Let `Φ` be a measurable left `Λ`-invariant complex function,
integrable on the strict fundamental domain `D`, whose averages `∫_C Φ(j v · g) dν(v)` all vanish.
If `0 < ν C < ∞`, then `∫_D Φ dμ = 0`. -/
theorem setIntegral_eq_zero_of_fibreAverage_eq_zero {Φ : H → ℂ} (hΦm : Measurable Φ)
    (hΦΛ : ∀ l : Λ, ∀ x, Φ ((l : H) * x) = Φ x) (hC0 : ν C ≠ 0) (hCtop : ν C ≠ ∞)
    (hint : IntegrableOn Φ D μ) (havg : ∀ g, ∫ v in C, Φ (j v * g) ∂ν = 0) :
    ∫ g in D, Φ g ∂μ = 0 := by
  have hCpos : (ν C).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hC0, hCtop⟩
  -- The real and imaginary parts.
  have hpart : ∀ (f : ℂ → ℝ), Continuous f → (∀ z w : ℂ, f (z + w) = f z + f w) →
      (∀ (c : ℝ) (z : ℂ), f ((c : ℂ) * z) = c * f z) →
      (∀ z : ℂ, |f z| ≤ ‖z‖) →
      (∀ (ρ : Measure V) {F : V → ℂ}, Integrable F ρ → ∫ v, f (F v) ∂ρ = f (∫ v, F v ∂ρ)) →
      (∀ {F : H → ℂ}, IntegrableOn F D μ → ∫ g in D, f (F g) ∂μ = f (∫ g in D, F g ∂μ)) →
      f (∫ g in D, Φ g ∂μ) = 0 := by
    intro f hf _ hfsmul hfle hfintV hfintH
    have hum : Measurable fun x => f (Φ x) := hf.measurable.comp hΦm
    have hintu : IntegrableOn (fun x => f (Φ x)) D μ :=
      hint.norm.mono' hum.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hfle _)
    obtain ⟨hI, heq⟩ := integral_prod_fibre μ Λ D hDm hD j hj hjinj Γ hΓ cj hcj hΓc ν hcjm C hCm
      hC hum (fun l x => by simp only [hΦΛ]) hCtop hintu
    -- The complex integrand is integrable on the product as well.
    have hnorm := integral_prod_fibre μ Λ D hDm hD j hj hjinj Γ hΓ cj hcj hΓc ν hcjm C hCm
      hC hΦm.norm (fun l x => by simp only [hΦΛ]) hCtop hint.norm
    have hIc : Integrable (fun q : H × V => Φ (j q.2 * q.1)) ((μ.restrict D).prod (ν.restrict C)) :=
      hnorm.1.mono' (hΦm.comp ((hj.comp measurable_snd).mul measurable_fst)).aestronglyMeasurable
        (Eventually.of_forall fun q => le_rfl)
    rw [integral_prod _ hI] at heq
    have hzero : ∫ g in D, ∫ v in C, f (Φ (j v * g)) ∂ν ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hIc.prod_right_ae] with g hg
      rw [hfintV _ hg, havg g]
      simpa using hfsmul 0 0
    rw [hzero, hfintH hint] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left hCpos
  apply Complex.ext
  · rw [Complex.zero_re]
    refine hpart Complex.re Complex.continuous_re (fun z w => Complex.add_re z w)
      (fun c z => by simp) (fun z => Complex.abs_re_le_norm z)
      (fun ρ F hF => integral_re hF) (fun hF => integral_re hF)
  · rw [Complex.zero_im]
    refine hpart Complex.im Complex.continuous_im (fun z w => Complex.add_im z w)
      (fun c z => by simp) (fun z => Complex.abs_im_le_norm z)
      (fun ρ F hF => integral_im hF) (fun hF => integral_im hF)

end FibreAverage

end Langlands.Analysis.FundamentalDomainUnfolding
