import Langlands.Representation.RealReductive.InductionExtension

/-!
# The translation bound for the normalized induced representation

For a parabolic pair `P` of a linear real reductive group `R : RealReductiveGroup 𝔸 G`, with
`K = R.maximalCompact`, its normalized Haar measure `dk = R.maximalCompactHaar`, and the closed
subgroup `S = Z_G(A) N = P.inducingSubgroup` of the module `InductionExtension`, this module proves
that left translation of the smooth vectors of the normalized induced representation is bounded
for the norm `‖F‖² = ∫_K ‖F(k)‖² dk`, locally uniformly in the group element:

* `exists_norm_restrict_translation_le`: for compact `C ⊆ G` there is `B` with
  `‖(g F)|_K‖ ≤ B ‖F|_K‖` in `L²(K, σ.Space)` for all `g ∈ C` and all smooth vectors `F`, where
  `(g F)(x) = F(g⁻¹ x)` (`normalizedInductionTranslation`);
* `exists_lintegral_translate_le`: the same bound in integral form, for any nonzero left
  invariant measure on `G` finite on compact sets.

The argument averages over `K` and uses no modular functions: for a left `K`-invariant set
`Ω = K U` with `U ⊆ S` compact, `∫_Ω Ψ dμ = ∫_Ω (∫_K Ψ(k x) dk) dμ(x)`
(`setLIntegral_eq_setLIntegral_lintegral_maximalCompact`), and the covariance
`F(x s) = (σ ⊗ e^{ν+ρ})(s)⁻¹ F(x)` with the bound of `‖(σ ⊗ e^{ν+ρ})(s)‖` on compact sets
(`exists_nnnorm_inducingRep_le`, Banach–Steinhaus) compares `∫_K ‖F‖²` with `∫_{K U} ‖F‖² dμ`
from both sides.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Topology
open scoped ENNReal NNReal Pointwise

universe u v w

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-- The sets `K U` are stable under left multiplication by `K`. -/
theorem mul_mem_compact_mul_iff {U : Set G} {k : G} (hk : k ∈ R.maximalCompact) (x : G) :
    k * x ∈ (R.maximalCompact : Set G) * U ↔ x ∈ (R.maximalCompact : Set G) * U := by
  constructor
  · rintro ⟨k', hk', u, hu, h⟩
    exact ⟨k⁻¹ * k', R.maximalCompact.mul_mem (R.maximalCompact.inv_mem hk) hk', u, hu, by
      dsimp only at h ⊢
      rw [mul_assoc, h, inv_mul_cancel_left]⟩
  · rintro ⟨k', hk', u, hu, rfl⟩
    exact ⟨k * k', R.maximalCompact.mul_mem hk hk', u, hu, mul_assoc _ _ _⟩

/-- Right invariance of `dk` in the form used below. -/
theorem lintegral_maximalCompact_mul (Ψ : G → ℝ≥0∞) {k₀ : G} (hk₀ : k₀ ∈ R.maximalCompact)
    (u : G) :
    ∫⁻ k : R.maximalCompact, Ψ (k * (k₀ * u)) ∂R.maximalCompactHaar =
      ∫⁻ k : R.maximalCompact, Ψ (k * u) ∂R.maximalCompactHaar := by
  have h := lintegral_mul_right_eq_self (μ := R.maximalCompactHaar)
    (fun k : R.maximalCompact => Ψ (k * u)) ⟨k₀, hk₀⟩
  simpa only [Subgroup.coe_mul, mul_assoc] using h

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] [SFinite μ]

/-- **Averaging over `K`**: for a left `K`-invariant measurable set `Ω` and a left invariant
measure `μ` on `G`, `∫_Ω Ψ dμ = ∫_Ω (∫_K Ψ(k x) dk) dμ(x)`. -/
theorem setLIntegral_eq_setLIntegral_lintegral_maximalCompact {Ω : Set G}
    (hΩ : MeasurableSet Ω) (hK : ∀ k : R.maximalCompact, ∀ x, (k : G) * x ∈ Ω ↔ x ∈ Ω)
    {Ψ : G → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ x in Ω, Ψ x ∂μ = ∫⁻ x in Ω, ∫⁻ k : R.maximalCompact, Ψ (k * x) ∂R.maximalCompactHaar ∂μ := by
  have := R.secondCountableTopology
  have hmul : Measurable fun p : R.maximalCompact × G => (p.1 : G) * p.2 :=
    ((continuous_subtype_val.comp continuous_fst).mul continuous_snd).measurable
  have hm : AEMeasurable (Function.uncurry fun (k : R.maximalCompact) (x : G) =>
      Ω.indicator (fun x => Ψ (k * x)) x) (R.maximalCompactHaar.prod μ) := by
    refine ((hΨ.comp hmul).indicator (measurable_snd hΩ)).aemeasurable.congr
      (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p.2 ∈ Ω
    · rw [Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' Ω from hp)]
      simp only [Function.uncurry, Set.indicator_of_mem hp, Function.comp_apply]
    · rw [Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' Ω from hp)]
      simp only [Function.uncurry, Set.indicator_of_notMem hp]
  calc ∫⁻ x in Ω, Ψ x ∂μ
      = ∫⁻ _ : R.maximalCompact, ∫⁻ x in Ω, Ψ x ∂μ ∂R.maximalCompactHaar := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ k : R.maximalCompact, ∫⁻ x, Ω.indicator (fun x => Ψ (k * x)) x ∂μ
          ∂R.maximalCompactHaar := by
        refine lintegral_congr fun k => ?_
        rw [← lintegral_indicator hΩ, ← lintegral_mul_left_eq_self (Ω.indicator Ψ) (k : G)]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ Ω
        · rw [Set.indicator_of_mem ((hK k x).mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (mt (hK k x).mp hx), Set.indicator_of_notMem hx]
    _ = ∫⁻ x, ∫⁻ k : R.maximalCompact, Ω.indicator (fun x => Ψ (k * x)) x
          ∂R.maximalCompactHaar ∂μ := lintegral_lintegral_swap hm
    _ = ∫⁻ x in Ω, ∫⁻ k : R.maximalCompact, Ψ (k * x) ∂R.maximalCompactHaar ∂μ := by
        rw [← lintegral_indicator hΩ]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ Ω <;> simp [hx]

/-- **Upper bound by averaging**: if `Ψ(x u) ≤ c Ψ(x)` for `u ∈ U`, then
`∫_{K U} Ψ dμ ≤ c (∫_K Ψ dk) μ(K U)`. -/
theorem setLIntegral_compact_mul_le {U : Set G}
    (hΩ : MeasurableSet ((R.maximalCompact : Set G) * U)) {Ψ : G → ℝ≥0∞} (hΨ : Measurable Ψ)
    {c : ℝ≥0∞} (hc : ∀ x, ∀ u ∈ U, Ψ (x * u) ≤ c * Ψ x) :
    ∫⁻ x in (R.maximalCompact : Set G) * U, Ψ x ∂μ ≤
      c * (∫⁻ k : R.maximalCompact, Ψ k ∂R.maximalCompactHaar) *
        μ ((R.maximalCompact : Set G) * U) := by
  rw [R.setLIntegral_eq_setLIntegral_lintegral_maximalCompact μ hΩ
    (fun k x => R.mul_mem_compact_mul_iff k.2 x) hΨ,
    ← setLIntegral_const ((R.maximalCompact : Set G) * U)
      (c * ∫⁻ k : R.maximalCompact, Ψ k ∂R.maximalCompactHaar)]
  refine setLIntegral_mono' hΩ fun x hx => ?_
  obtain ⟨k₀, hk₀, u, hu, rfl⟩ := hx
  rw [R.lintegral_maximalCompact_mul Ψ hk₀ u]
  calc ∫⁻ k : R.maximalCompact, Ψ (k * u) ∂R.maximalCompactHaar
      ≤ ∫⁻ k : R.maximalCompact, c * Ψ k ∂R.maximalCompactHaar :=
        lintegral_mono fun k => hc k u hu
    _ = c * ∫⁻ k : R.maximalCompact, Ψ k ∂R.maximalCompactHaar :=
        lintegral_const_mul c (hΨ.comp continuous_subtype_val.measurable)

/-- **Lower bound by averaging**: if `Ψ(x) ≤ c Ψ(x u)` for `u ∈ U`, then
`(∫_K Ψ dk) μ(K U) ≤ c ∫_{K U} Ψ dμ`. -/
theorem lintegral_mul_le_setLIntegral_compact_mul {U : Set G}
    (hΩ : MeasurableSet ((R.maximalCompact : Set G) * U)) {Ψ : G → ℝ≥0∞} (hΨ : Measurable Ψ)
    {c : ℝ≥0∞} (hc_top : c ≠ ∞) (hc : ∀ x, ∀ u ∈ U, Ψ x ≤ c * Ψ (x * u)) :
    (∫⁻ k : R.maximalCompact, Ψ k ∂R.maximalCompactHaar) * μ ((R.maximalCompact : Set G) * U) ≤
      c * ∫⁻ x in (R.maximalCompact : Set G) * U, Ψ x ∂μ := by
  rw [R.setLIntegral_eq_setLIntegral_lintegral_maximalCompact μ hΩ
    (fun k x => R.mul_mem_compact_mul_iff k.2 x) hΨ,
    ← setLIntegral_const ((R.maximalCompact : Set G) * U)
      (∫⁻ k : R.maximalCompact, Ψ k ∂R.maximalCompactHaar),
    ← lintegral_const_mul' c _ hc_top]
  refine setLIntegral_mono' hΩ fun x hx => ?_
  obtain ⟨k₀, hk₀, u, hu, rfl⟩ := hx
  rw [R.lintegral_maximalCompact_mul Ψ hk₀ u]
  calc ∫⁻ k : R.maximalCompact, Ψ k ∂R.maximalCompactHaar
      ≤ ∫⁻ k : R.maximalCompact, c * Ψ (k * u) ∂R.maximalCompactHaar :=
        lintegral_mono fun k => hc k u hu
    _ = c * ∫⁻ k : R.maximalCompact, Ψ (k * u) ∂R.maximalCompactHaar :=
        lintegral_const_mul' c _ hc_top

end RealReductiveGroup

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- The operators `inducingRep σ ν s` are uniformly bounded for `s` in a compact set
(Banach–Steinhaus). -/
theorem exists_nnnorm_inducingRep_le {U : Set G} (hU : IsCompact U) :
    ∃ C : ℝ≥0, ∀ s : P.inducingSubgroup, (s : G) ∈ U → ‖P.inducingRep σ ν s‖₊ ≤ C := by
  have hU' : IsCompact (Subtype.val ⁻¹' U : Set P.inducingSubgroup) :=
    P.isClosed_inducingSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage hU
  have h : ∀ v : σ.Space, ∃ C, ∀ s : (Subtype.val ⁻¹' U : Set P.inducingSubgroup),
      ‖P.inducingRep σ ν s v‖ ≤ C := fun v => by
    obtain ⟨C, hC⟩ := hU'.exists_bound_of_continuousOn (f := fun s => P.inducingRep σ ν s v)
      ((P.continuous_inducingRep_apply σ ν).comp
        (continuous_id.prodMk continuous_const)).continuousOn
    exact ⟨C, fun s => hC s s.2⟩
  obtain ⟨C, hC⟩ := banach_steinhaus
    (g := fun s : (Subtype.val ⁻¹' U : Set P.inducingSubgroup) => P.inducingRep σ ν s) h
  refine ⟨C.toNNReal, fun s hs => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact (hC ⟨s, hs⟩).trans (le_max_left _ _)

theorem nnnorm_apply_mul_le {F : G → σ.Space} (hF : F ∈ P.normalizedInductionSmooth σ ν)
    {C : ℝ≥0} (x : G) (s : P.inducingSubgroup) (hs : ‖P.inducingRep σ ν s⁻¹‖₊ ≤ C) :
    ‖F (x * s)‖₊ ≤ C * ‖F x‖₊ := by
  rw [P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν hF x s]
  exact (ContinuousLinearMap.le_opNNNorm _ _).trans (by gcongr)

/-- For a compact `U ⊆ Z_G(A) N` there is `c` with `‖F(x u)‖² ≤ c ‖F(x)‖²` and
`‖F(x)‖² ≤ c ‖F(x u)‖²` for all smooth vectors `F`, `x ∈ G` and `u ∈ U`. -/
theorem exists_nnnorm_sq_le {U : Set G} (hU : IsCompact U) (hUS : U ⊆ P.inducingSubgroup) :
    ∃ c : ℝ≥0, ∀ F ∈ P.normalizedInductionSmooth σ ν, ∀ x : G, ∀ u ∈ U,
      (‖F (x * u)‖₊ : ℝ≥0∞) ^ 2 ≤ c * (‖F x‖₊ : ℝ≥0∞) ^ 2 ∧
        (‖F x‖₊ : ℝ≥0∞) ^ 2 ≤ c * (‖F (x * u)‖₊ : ℝ≥0∞) ^ 2 := by
  obtain ⟨C, hC⟩ := P.exists_nnnorm_inducingRep_le σ ν (hU.union hU.inv)
  refine ⟨C ^ 2, fun F hF x u hu => ⟨?_, ?_⟩⟩
  · have h := P.nnnorm_apply_mul_le σ ν hF x ⟨u, hUS hu⟩
      (hC _ (Or.inr (by simpa using hu)))
    calc (‖F (x * u)‖₊ : ℝ≥0∞) ^ 2 ≤ ((C * ‖F x‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 := by
          gcongr
      _ = ((C ^ 2 : ℝ≥0) : ℝ≥0∞) * (‖F x‖₊ : ℝ≥0∞) ^ 2 := by push_cast; ring
  · have hs : ‖P.inducingRep σ ν (⟨u, hUS hu⟩⁻¹ : P.inducingSubgroup)⁻¹‖₊ ≤ C := by
      rw [inv_inv]
      exact hC _ (Or.inl hu)
    have h := P.nnnorm_apply_mul_le σ ν hF (x * u) _ hs
    simp only [Subgroup.coe_inv, mul_inv_cancel_right] at h
    calc (‖F x‖₊ : ℝ≥0∞) ^ 2 ≤ ((C * ‖F (x * u)‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 := by
          gcongr
      _ = ((C ^ 2 : ℝ≥0) : ℝ≥0∞) * (‖F (x * u)‖₊ : ℝ≥0∞) ^ 2 := by push_cast; ring

/-- Some compact `U ⊆ Z_G(A) N` has `μ(K U) ≠ 0`, since `G` is the countable union of the
sets `K (Z_G(A) N ∩ C_n)` for a compact exhaustion `(C_n)` of `G`. -/
theorem exists_isCompact_measure_compact_mul_ne_zero [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] (μ : Measure G) (hμ : μ ≠ 0) :
    ∃ U : Set G, IsCompact U ∧ U ⊆ P.inducingSubgroup ∧
      μ ((R.maximalCompact : Set G) * U) ≠ 0 := by
  have := R.secondCountableTopology
  by_contra h
  push Not at h
  apply hμ
  rw [← Measure.measure_univ_eq_zero]
  refine measure_mono_null (fun g _ => ?_) (measure_iUnion_null fun n => h
    ((P.inducingSubgroup : Set G) ∩ compactCovering G n)
    ((isCompact_compactCovering G n).inter_left P.isClosed_inducingSubgroup)
    Set.inter_subset_left)
  obtain ⟨k, s, hks⟩ := P.exists_compact_mul_inducing g
  obtain ⟨n, hn⟩ := exists_mem_compactCovering (s : G)
  exact Set.mem_iUnion.mpr ⟨n, k, k.2, s, ⟨s.2, hn⟩, hks⟩

/-- **The translation bound in `L²(K)`**, in integral form: for a compact `C ⊆ G` there is `B`
with `∫_K ‖F(g⁻¹ k)‖² dk ≤ B ∫_K ‖F(k)‖² dk` for all `g ∈ C` and all smooth vectors `F`. -/
theorem exists_lintegral_translate_le [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    (hμ : μ ≠ 0) {C : Set G} (hC : IsCompact C) :
    ∃ B : ℝ≥0, ∀ g ∈ C, ∀ F ∈ P.normalizedInductionSmooth σ ν,
      ∫⁻ k : R.maximalCompact, (‖F (g⁻¹ * k)‖₊ : ℝ≥0∞) ^ 2 ∂R.maximalCompactHaar ≤
        B * ∫⁻ k : R.maximalCompact, (‖F k‖₊ : ℝ≥0∞) ^ 2 ∂R.maximalCompactHaar := by
  have := R.secondCountableTopology
  have := R.t2Space
  obtain ⟨U₀, hU₀, hU₀S, hμU₀⟩ := P.exists_isCompact_measure_compact_mul_ne_zero μ hμ
  have hK : IsCompact (R.maximalCompact : Set G) := R.isMaximalCompact.1
  set Ω₀ := (R.maximalCompact : Set G) * U₀ with hΩ₀_def
  have hΩ₀ : IsCompact Ω₀ := hK.mul hU₀
  set U₁ := (P.inducingSubgroup : Set G) ∩ ((R.maximalCompact : Set G) * C⁻¹ * Ω₀) with hU₁_def
  have hU₁ : IsCompact U₁ := ((hK.mul hC.inv).mul hΩ₀).inter_left P.isClosed_inducingSubgroup
  set Ω₁ := (R.maximalCompact : Set G) * U₁ with hΩ₁_def
  have hΩ₁ : IsCompact Ω₁ := hK.mul hU₁
  obtain ⟨c₀, hc₀⟩ := P.exists_nnnorm_sq_le σ ν hU₀ hU₀S
  obtain ⟨c₁, hc₁⟩ := P.exists_nnnorm_sq_le σ ν hU₁ Set.inter_subset_left
  have hμΩ₀ : μ Ω₀ ≠ ∞ := hΩ₀.measure_lt_top.ne
  have hμΩ₁ : μ Ω₁ ≠ ∞ := hΩ₁.measure_lt_top.ne
  refine ⟨c₀ * c₁ * (μ Ω₁ / μ Ω₀).toNNReal, fun g hg F hF => ?_⟩
  have hFc : Continuous F := continuous_of_mem_normalizedInductionSmooth hF
  have hΦ : Measurable fun x => (‖F x‖₊ : ℝ≥0∞) ^ 2 :=
    (hFc.nnnorm.measurable.coe_nnreal_ennreal).pow_const 2
  have hΦg : Measurable fun x => (‖F (g⁻¹ * x)‖₊ : ℝ≥0∞) ^ 2 :=
    hΦ.comp (measurable_const_mul g⁻¹)
  have h1 := R.lintegral_mul_le_setLIntegral_compact_mul μ hΩ₀.isClosed.measurableSet hΦg
    ENNReal.coe_ne_top (fun x u hu => by
      simpa only [mul_assoc] using (hc₀ F hF (g⁻¹ * x) u hu).2)
  have h2 : ∫⁻ x in Ω₀, (‖F (g⁻¹ * x)‖₊ : ℝ≥0∞) ^ 2 ∂μ ≤
      ∫⁻ x in Ω₁, (‖F x‖₊ : ℝ≥0∞) ^ 2 ∂μ := by
    rw [← lintegral_indicator hΩ₀.isClosed.measurableSet,
      ← lintegral_mul_left_eq_self
        (Ω₀.indicator fun x => (‖F (g⁻¹ * x)‖₊ : ℝ≥0∞) ^ 2) g,
      ← lintegral_indicator hΩ₁.isClosed.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : g * x ∈ Ω₀
    · have hmem : x ∈ Ω₁ := by
        obtain ⟨κ, s, hκs⟩ := P.exists_compact_mul_inducing x
        refine ⟨κ, κ.2, s, ⟨s.2, ⟨(κ : G)⁻¹ * g⁻¹, ⟨(κ : G)⁻¹,
          R.maximalCompact.inv_mem κ.2, g⁻¹, Set.inv_mem_inv.mpr hg, rfl⟩, g * x, hx, ?_⟩⟩, hκs⟩
        dsimp only
        rw [mul_assoc, inv_mul_cancel_left, ← hκs, inv_mul_cancel_left]
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hmem, inv_mul_cancel_left,
        le_refl]
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  have h3 := R.setLIntegral_compact_mul_le μ hΩ₁.isClosed.measurableSet hΦ
    (fun x u hu => (hc₁ F hF x u hu).1)
  set I := ∫⁻ k : R.maximalCompact, (‖F k‖₊ : ℝ≥0∞) ^ 2 ∂R.maximalCompactHaar
  set Ig := ∫⁻ k : R.maximalCompact, (‖F (g⁻¹ * k)‖₊ : ℝ≥0∞) ^ 2 ∂R.maximalCompactHaar
  have key : Ig * μ Ω₀ ≤ (c₀ * c₁ * μ Ω₁) * I :=
    calc Ig * μ Ω₀ ≤ c₀ * ∫⁻ x in Ω₀, (‖F (g⁻¹ * x)‖₊ : ℝ≥0∞) ^ 2 ∂μ := h1
      _ ≤ c₀ * ∫⁻ x in Ω₁, (‖F x‖₊ : ℝ≥0∞) ^ 2 ∂μ := by gcongr
      _ ≤ c₀ * (c₁ * I * μ Ω₁) := by gcongr
      _ = (c₀ * c₁ * μ Ω₁) * I := by ring
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.div_ne_top hμΩ₁ hμU₀),
    ← ENNReal.mul_le_mul_iff_left hμU₀ hμΩ₀]
  calc Ig * μ Ω₀ ≤ (c₀ * c₁ * μ Ω₁) * I := key
    _ = c₀ * c₁ * (μ Ω₁ / μ Ω₀ * μ Ω₀) * I := by rw [ENNReal.div_mul_cancel hμU₀ hμΩ₀]
    _ = c₀ * c₁ * (μ Ω₁ / μ Ω₀) * I * μ Ω₀ := by ring

/-- **The translation bound**: for a compact `C ⊆ G` there is `B` with
`‖(g F)|_K‖ ≤ B ‖F|_K‖` in `L²(K, σ.Space)` for all `g ∈ C` and all smooth vectors `F`. -/
theorem exists_norm_restrict_translation_le {C : Set G} (hC : IsCompact C) :
    ∃ B : ℝ, ∀ g ∈ C, ∀ F : P.normalizedInductionSmooth σ ν,
      ‖P.normalizedInductionRestrict σ ν (P.normalizedInductionTranslation σ ν g F)‖ ≤
        B * ‖P.normalizedInductionRestrict σ ν F‖ := by
  let : NormedRing 𝔸 := moduleNormedRing 𝔸
  let : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
  have := R.secondCountableTopology
  have := R.t2Space
  let : ChartedSpace R.lieAlgebra G := R.expChartedSpace
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨B, hB⟩ := P.exists_lintegral_translate_le σ ν (Measure.haar : Measure G)
    (NeZero.ne _) hC
  have hE : ∀ F' : P.normalizedInductionSmooth σ ν,
      eLpNorm (P.normalizedInductionRestrict σ ν F') 2 R.maximalCompactHaar =
        (∫⁻ k : R.maximalCompact, (‖F'.1 k‖₊ : ℝ≥0∞) ^ 2 ∂R.maximalCompactHaar) ^ (1 / 2 : ℝ) :=
    fun F' => by
      rw [eLpNorm_congr_ae (coeFn_normalizedInductionRestrict P σ ν F'),
        eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun k : R.maximalCompact => F'.1 k)
          two_ne_zero ENNReal.ofNat_ne_top
          ((continuous_of_mem_normalizedInductionSmooth F'.2).comp
            continuous_subtype_val).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, enorm_eq_nnnorm]
  refine ⟨((B : ℝ≥0∞) ^ (1 / 2 : ℝ)).toReal, fun g hg F => ?_⟩
  have hI := hB g hg F.1 F.2
  have hfin : (∫⁻ k : R.maximalCompact, (‖F.1 k‖₊ : ℝ≥0∞) ^ 2 ∂R.maximalCompactHaar) ^
      (1 / 2 : ℝ) ≠ ∞ := by
    rw [← hE]
    exact Lp.eLpNorm_ne_top _
  rw [Lp.norm_def, Lp.norm_def, hE, hE]
  simp only [normalizedInductionTranslation_apply]
  rw [← ENNReal.toReal_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine ENNReal.toReal_mono ?_ (ENNReal.rpow_le_rpow hI (by norm_num))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top) hfin

end ParabolicPair

end Langlands.RealReductive
