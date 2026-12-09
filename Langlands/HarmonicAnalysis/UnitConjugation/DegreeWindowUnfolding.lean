import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitalMeasure

/-! # Unfolding orbital integrals along a degree window -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Set QuotientIntegration
open scoped Pointwise ENNReal

section Counting

variable {G α : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

/-- A set that is the disjoint union of finitely many left translates `g_a P` of a measurable set
`P`, indexed by the values `a ∈ A` of a map `Φ`, has measure `#A · μ P` for a left-invariant
measure `μ`. -/
theorem measure_eq_ncard_mul_of_fibres (μ : Measure G) [μ.IsMulLeftInvariant] {P : Set G}
    (hP : MeasurableSet P) {X : Set G} (Φ : G → α) {A : Set α} (hA : A.Finite)
    (hX : X ⊆ Φ ⁻¹' A) (hfib : ∀ a ∈ A, ∃ g : G, X ∩ Φ ⁻¹' {a} = g • P) :
    μ X = A.ncard * μ P := by
  classical
  choose! g hg using hfib
  have hXeq : X = ⋃ a ∈ hA.toFinset, X ∩ Φ ⁻¹' {a} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, Finite.mem_toFinset,
      exists_prop]
    exact ⟨fun hx => ⟨Φ x, hX hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  rw [hXeq, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl fun a ha => by
        rw [hg a ((Finite.mem_toFinset hA).mp ha), measure_smul]]
    rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card A hA]
  · intro a _ b _ hab
    exact Disjoint.mono inter_subset_right inter_subset_right
      ((disjoint_singleton.mpr hab).preimage Φ)
  · intro a ha
    rw [hg a ((Finite.mem_toFinset hA).mp ha)]
    exact hP.const_smul _

end Counting

section Lift

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A compact set of left cosets `H g` is covered by the cosets of a compact subset of a locally
compact group. -/
theorem exists_isCompact_leftQuotient_lift [LocallyCompactSpace G] (H : Subgroup G)
    {Q : Set (LeftQuotient H)} (hQ : IsCompact Q) :
    ∃ Ω : Set G, IsCompact Ω ∧
      ∀ g : G, leftQuotientMap H g ∈ Q → ∃ c ∈ H, ∃ ω ∈ Ω, g = c * ω := by
  classical
  have hopen := (leftQuotient_isOpenQuotientMap H).isOpenMap
  choose K hKc hK using fun q : LeftQuotient H => exists_compact_mem_nhds (Quotient.out q)
  obtain ⟨t, ht⟩ := hQ.elim_nhds_subcover' (fun q _ => leftQuotientMap H '' K q) fun q _ => by
    have := hopen.image_mem_nhds (hK q)
    simpa only [leftQuotientMap_apply, Quotient.out_eq] using this
  refine ⟨⋃ q ∈ t, K q, t.isCompact_biUnion fun q _ => hKc q, fun g hg => ?_⟩
  obtain ⟨q, hq, hgq⟩ := mem_iUnion₂.mp (ht hg)
  obtain ⟨ω, hω, hωg⟩ := hgq
  have hrel : g * ω⁻¹ ∈ H := by
    have := Quotient.exact hωg
    exact QuotientGroup.rightRel_apply.mp this
  exact ⟨g * ω⁻¹, hrel, ω, mem_iUnion₂.mpr ⟨q, hq, hω⟩, by group⟩

end Lift

section Window

variable {G : Type*} [Group G]

/-- The degree map as a monoid homomorphism to `Multiplicative ℤ`. -/
def degreeHom (deg : G → ℤ) (hmul : ∀ a b, deg (a * b) = deg a + deg b) :
    G →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (deg g)
  map_one' := by
    have h := hmul 1 1
    rw [mul_one] at h
    change Multiplicative.ofAdd (deg 1) = Multiplicative.ofAdd 0
    congr 1
    linarith
  map_mul' a b := by
    change Multiplicative.ofAdd (deg (a * b)) = Multiplicative.ofAdd (deg a + deg b)
    rw [hmul]

theorem deg_zpow (deg : G → ℤ) (hmul : ∀ a b, deg (a * b) = deg a + deg b) (g : G) (k : ℤ) :
    deg (g ^ k) = k * deg g := by
  have h := map_zpow (degreeHom deg hmul) g k
  change Multiplicative.ofAdd (deg (g ^ k)) = (Multiplicative.ofAdd (deg g)) ^ k at h
  rw [← ofAdd_zsmul] at h
  simpa using h

theorem deg_inv (deg : G → ℤ) (hmul : ∀ a b, deg (a * b) = deg a + deg b) (g : G) :
    deg g⁻¹ = -deg g := by
  have h := deg_zpow deg hmul g (-1)
  rw [zpow_neg_one] at h
  rw [h]
  ring

/-- If `deg` maps `H` into `h ℤ` and some `c₁ ∈ H` has degree `h > 0`, then the elements of `H`
whose degree lies in a window `[a, a + h)` form one coset `c C₀` of the degree-zero part. -/
theorem exists_eq_smul_setOf_deg_eq_zero (deg : G → ℤ)
    (hmul : ∀ a b, deg (a * b) = deg a + deg b) (H : Subgroup G) {h : ℤ} (hh : 0 < h)
    (hdvd : ∀ c ∈ H, h ∣ deg c) {c₁ : G} (hc₁ : c₁ ∈ H) (hdeg₁ : deg c₁ = h) (a : ℤ) :
    ∃ c : H, {x : H | deg x ∈ Ico a (a + h)} = c • {x : H | deg x = 0} := by
  set k := -((-a) / h) with hk
  have hkr : 0 ≤ k * h - a ∧ k * h - a < h := by
    have h1 := Int.emod_add_mul_ediv (-a) h
    have h2 := Int.emod_nonneg (-a) hh.ne'
    have h3 := Int.emod_lt_of_pos (-a) hh
    constructor <;> nlinarith
  refine ⟨⟨c₁, hc₁⟩ ^ k, Set.ext fun x => ?_⟩
  rw [mem_smul_set_iff_inv_smul_mem, mem_ofPred_eq, mem_ofPred_eq, smul_eq_mul]
  have hdx : deg ((⟨c₁, hc₁⟩ ^ k : H)⁻¹ * x : H) = deg (x : G) - k * h := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, SubgroupClass.coe_zpow, hmul, deg_inv deg hmul,
      deg_zpow deg hmul, hdeg₁]
    ring
  rw [hdx, mem_Ico]
  obtain ⟨l, hl⟩ := hdvd x x.2
  rw [hl]
  constructor
  · rintro ⟨h1, h2⟩
    have : l = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : h * l ≤ h * k - h := by nlinarith
        linarith
      · have : h * k + h ≤ h * l := by nlinarith
        linarith
    rw [this]
    ring
  · intro h0
    have : h * l = k * h := by linarith
    constructor <;> linarith

end Window

section CompactWindow

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Let `deg : G → ℤ` be a continuous homomorphism whose restriction to `H` has image `h ℤ` with
`h > 0` (every element of `H` has degree divisible by `h`, and some element of `H` has degree
`h`), and let the degree-zero part of `H` be compact. Then the elements of degree in `[a, b]`
whose cosets `H g` lie in a compact set form a relatively compact set. -/
theorem exists_isCompact_window (deg : G → ℤ) (hdeg : Continuous deg)
    (hmul : ∀ a b, deg (a * b) = deg a + deg b) (H : Subgroup G) {h : ℤ} (hh : 0 < h)
    (hdvd : ∀ c ∈ H, h ∣ deg c) {c₁ : G} (hc₁ : c₁ ∈ H) (hdeg₁ : deg c₁ = h)
    (hC₀ : IsCompact {c : G | c ∈ H ∧ deg c = 0}) {Q : Set (LeftQuotient H)}
    (hQ : IsCompact Q) (a b : ℤ) :
    ∃ Ω : Set G, IsCompact Ω ∧ {g | leftQuotientMap H g ∈ Q ∧ deg g ∈ Icc a b} ⊆ Ω := by
  obtain ⟨Ω, hΩ, hlift⟩ := exists_isCompact_leftQuotient_lift H hQ
  obtain ⟨M, hM⟩ := ((hΩ.image (continuous_abs.comp hdeg)).finite_of_discrete).bddAbove
  set N := M + |a| + |b|
  refine ⟨(⋃ k ∈ Finset.Icc (-N) N, (fun x => c₁ ^ k * x) '' {c : G | c ∈ H ∧ deg c = 0}) * Ω,
    (Finset.isCompact_biUnion _ fun k _ =>
      hC₀.image (continuous_const.mul continuous_id)).mul hΩ, ?_⟩
  rintro g ⟨hgQ, hgdeg⟩
  obtain ⟨c, hc, ω, hω, rfl⟩ := hlift g hgQ
  obtain ⟨l, hl⟩ := hdvd c hc
  have hωM : |deg ω| ≤ M := hM ⟨ω, hω, rfl⟩
  rw [hmul, mem_Icc] at hgdeg
  have habs : |l| ≤ N := by
    have h1 : |h * l| ≤ M + |a| + |b| := by
      have ha := neg_abs_le a
      have hb := le_abs_self b
      have ha' := abs_nonneg a
      have hb' := abs_nonneg b
      rw [abs_le] at hωM ⊢
      constructor <;> linarith [hgdeg.1, hgdeg.2]
    have h2 : |l| ≤ |h * l| := by
      rw [abs_mul, abs_of_pos hh]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    linarith
  refine Set.mem_mul.mpr ⟨c₁ ^ l * (c₁ ^ (-l) * c), ?_, ω, hω, by group⟩
  refine mem_iUnion₂.mpr ⟨l, Finset.mem_Icc.mpr (abs_le.mp habs), c₁ ^ (-l) * c,
    ⟨H.mul_mem (H.zpow_mem hc₁ _) hc, ?_⟩, rfl⟩
  rw [hmul, deg_zpow deg hmul, hdeg₁, hl]
  ring

end CompactWindow

section Average

variable {G : Type*} [Group G] (H : Subgroup G) [MeasurableSpace H] [MeasurableMul H]
  (μH : Measure H) [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]

/-- Let `deg : G → ℤ` be a homomorphism whose restriction to `H` has image `h ℤ` with `h > 0`
(every element of `H` has degree divisible by `h`, and some element of `H` has degree `h`), and
let the degree-zero part `C₀` of `H` be measurable. Then the average over `H` of a left
`H`-invariant function `Φ` cut off to degrees in `[0, h)`, the total Bochner integral
`∫ x, (cut-off Φ)(x g) ∂μH`, is `(μH.real C₀ : ℂ) * Φ g`. Here `μH.real C₀` is the real-valued
measure of `C₀`: the usual volume when `μH C₀` is finite, and `0` when `μH C₀ = ∞`. In the latter
case the total integral is also `0`: the integrand is the constant `Φ g` on a left translate of
`C₀` and zero elsewhere, so it is identically zero when `Φ g = 0`, and its norm has infinite
integral (so the Bochner integral is `0` by convention) when `Φ g ≠ 0`. -/
theorem quotientAverage_indicator_window (deg : G → ℤ)
    (hmul : ∀ a b, deg (a * b) = deg a + deg b) {h : ℤ} (hh : 0 < h)
    (hdvd : ∀ c ∈ H, h ∣ deg c) {c₁ : G} (hc₁ : c₁ ∈ H) (hdeg₁ : deg c₁ = h)
    (hC₀ : MeasurableSet {x : H | deg x = 0}) (Φ : G → ℂ)
    (hΦ : ∀ c ∈ H, ∀ g, Φ (c * g) = Φ g) (g : G) :
    quotientAverage H μH ((deg ⁻¹' Ico 0 h).indicator Φ) (leftQuotientMap H g) =
      (μH.real {x : H | deg x = 0} : ℂ) * Φ g := by
  rw [leftQuotientMap_apply, quotientAverage_mk]
  obtain ⟨c, hc⟩ := exists_eq_smul_setOf_deg_eq_zero deg hmul H hh hdvd hc₁ hdeg₁ (-deg g)
  have hfun : (fun x : H => (deg ⁻¹' Ico 0 h).indicator Φ (x.val * g)) =
      {x : H | deg x ∈ Ico (-deg g) (-deg g + h)}.indicator (fun _ => Φ g) := by
    funext x
    by_cases hx : deg (x : G) ∈ Ico (-deg g) (-deg g + h)
    · have hx' : x.val * g ∈ deg ⁻¹' Ico 0 h := by
        rw [mem_preimage, hmul, mem_Ico]
        rw [mem_Ico] at hx
        constructor <;> linarith [hx.1, hx.2]
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem (show x ∈ _ from hx), hΦ _ x.2]
    · have hx' : x.val * g ∉ deg ⁻¹' Ico 0 h := by
        rw [mem_preimage, hmul, mem_Ico]
        rw [mem_Ico] at hx
        intro h'
        exact hx ⟨by linarith [h'.1], by linarith [h'.2]⟩
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem (show x ∉ _ from hx)]
  rw [hfun, hc, integral_indicator_const _ (hC₀.const_smul c), measureReal_def, measure_smul,
    ← measureReal_def, Complex.real_smul]

end Average

section Unfolding

variable {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
  [MeasurableSpace Aˣ] [LocallyCompactSpace Aˣ] {Y : A}
  [MeasurableSpace (conjugationCentralizer Y)] [BorelSpace (conjugationCentralizer Y)]
  [MeasurableMul (conjugationCentralizer Y)]
  [MeasurableSpace (LeftQuotient (conjugationCentralizer Y))]

/-- Unfolding along a degree window. Let `deg : Aˣ → ℤ` be a continuous homomorphism mapping the
centralizer `C` of `Y` onto `h ℤ` with `h > 0`, with compact degree-zero part `C₀`, and let the
orbit map `C g ↦ g⁻¹ Y g` be a closed embedding. Then for every continuous compactly supported
`f`, `(μH.real C₀ : ℂ) · ∫_{C \ Aˣ} f(g⁻¹ Y g) dν = ∫_{deg g ∈ [0, h)} f(g⁻¹ Y g) dμG`, where
`μH` is a left- and right-invariant measure on `C`, `ν` a quotient measure compatible with `μG`
and `μH`, and both integrals are total Bochner integrals. The factor `μH.real C₀` is the
real-valued measure of `C₀`; when `μH` is finite on compact sets, as a Haar measure is, it is the
usual volume of the compact set `C₀`, and when `μH C₀ = ∞` it is `0`. -/
theorem measureReal_mul_integral_orbitalIntegrand (μG : Measure Aˣ)
    (μH : Measure (conjugationCentralizer Y)) [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer Y)))
    (hν : IsCompatible (conjugationCentralizer Y) μG μH ν)
    (hemb : Topology.IsClosedEmbedding (orbitalPoint Y)) (deg : Aˣ → ℤ) (hdeg : Continuous deg)
    (hmul : ∀ a b, deg (a * b) = deg a + deg b) {h : ℤ} (hh : 0 < h)
    (hdvd : ∀ c ∈ conjugationCentralizer Y, h ∣ deg c) {c₁ : Aˣ}
    (hc₁ : c₁ ∈ conjugationCentralizer Y) (hdeg₁ : deg c₁ = h)
    (hC₀ : IsCompact {c : Aˣ | c ∈ conjugationCentralizer Y ∧ deg c = 0}) (f : A → ℂ)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    (μH.real {x : conjugationCentralizer Y | deg x = 0} : ℂ) *
        ∫ q, orbitalIntegrand Y f q ∂ν =
      ∫ g, (deg ⁻¹' Ico 0 h).indicator
        (fun g : Aˣ => f (((g⁻¹ : Aˣ) : A) * Y * (g : A))) g ∂μG := by
  set Φ : Aˣ → ℂ := fun g => f (((g⁻¹ : Aˣ) : A) * Y * (g : A)) with hΦdef
  have hΦc : Continuous Φ :=
    hf.comp ((Units.continuous_coe_inv.mul continuous_const).mul Units.continuous_val)
  have hΦinv : ∀ c ∈ conjugationCentralizer Y, ∀ g, Φ (c * g) = Φ g := fun c hc g => by
    have := orbitalIntegrand_mk Y f (c * g)
    rw [show orbitalIntegrand Y f (Quotient.mk _ (c * g)) = orbitalIntegrand Y f (Quotient.mk _ g)
      from congrArg (orbitalIntegrand Y f) (Quotient.sound (QuotientGroup.rightRel_apply.mpr
        (by simpa [mul_assoc] using hc)))] at this
    rw [orbitalIntegrand_mk] at this
    exact this.symm
  have hclopen : IsClopen (deg ⁻¹' Ico 0 h) := (isClopen_discrete _).preimage hdeg
  have hφc : Continuous ((deg ⁻¹' Ico 0 h).indicator Φ) := hclopen.continuous_indicator hΦc
  have hQ : IsCompact (orbitalPoint Y ⁻¹' tsupport f) := hemb.isCompact_preimage hfc
  obtain ⟨Ω, hΩ, hsub⟩ := exists_isCompact_window deg hdeg hmul (conjugationCentralizer Y) hh hdvd hc₁ hdeg₁ hC₀ hQ 0 h
  have hφs : HasCompactSupport ((deg ⁻¹' Ico 0 h).indicator Φ) := by
    refine HasCompactSupport.intro hΩ fun g hg => ?_
    by_cases hd : g ∈ deg ⁻¹' Ico 0 h
    · rw [Set.indicator_of_mem hd]
      have hq : leftQuotientMap (conjugationCentralizer Y) g ∉ orbitalPoint Y ⁻¹' tsupport f := fun hq =>
        hg (hsub ⟨hq, Ico_subset_Icc_self hd⟩)
      rw [mem_preimage, orbitalPoint_mk] at hq
      exact (image_eq_zero_of_notMem_tsupport hq : f _ = 0)
    · exact Set.indicator_of_notMem hd _
  have hC₀m : MeasurableSet {x : conjugationCentralizer Y | deg x = 0} :=
    ((isClosed_discrete {0}).preimage (hdeg.comp continuous_subtype_val)).measurableSet
  have havg : quotientAverage (conjugationCentralizer Y) μH ((deg ⁻¹' Ico 0 h).indicator Φ) =
      fun q => (μH.real {x : conjugationCentralizer Y | deg x = 0} : ℂ) * orbitalIntegrand Y f q := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      have := quotientAverage_indicator_window (conjugationCentralizer Y) μH deg hmul hh hdvd hc₁ hdeg₁ hC₀m Φ hΦinv g
      rw [leftQuotientMap_apply] at this
      rw [this, orbitalIntegrand_mk]
  rw [← hν.integral_formula _ hφc hφs, havg, integral_const_mul]

end Unfolding

end Langlands.HarmonicAnalysis.UnitConjugation
