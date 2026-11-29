import Langlands.Global.AdelicTemperedWeightedAction

/-! # Unfolding integrals over `[G] = G(F) \ G(𝔸)`

`∫_{G(𝔸)} f = ∫_{[G]} ∑_{q ∈ G(F)} f(q x)` for nonnegative measurable `f`, the finiteness of
`G(F) ∩ C` for compact `C`, a uniform bound for the number of `q` with `q x ∈ C`, and the
resulting bound for the `L²` norm on a compact set of the pullback of a function on `[G]`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global

open AdelicGroupPoints Langlands.GroupScheme

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Q" => RationalQuotient F G
local notation "Γ" => rationalSubgroup F G
local notation "μQ" => rationalQuotientHaarMeasure F G

/-- `G(F)` meets every compact set in a finite set. -/
theorem finite_rationalSubgroup_mem {C : Set (AdelicGroupPoints F G)} (hC : IsCompact C) :
    {q : Γ | (q : AdelicGroupPoints F G) ∈ C}.Finite := by
  have h := (Subgroup.tendsto_coe_cofinite_of_isDiscrete Γ (isDiscrete_rationalSubgroup F G))
    hC.compl_mem_cocompact
  rw [Filter.mem_map, Filter.mem_cofinite] at h
  have h' : (((↑) : Γ → AdelicGroupPoints F G) ⁻¹' C).Finite := by simpa using h
  exact h'

/-- The number of `q ∈ G(F)` with `q x ∈ C` is bounded uniformly in `x`. -/
theorem exists_tsum_indicator_le {C : Set (AdelicGroupPoints F G)} (hC : IsCompact C) :
    ∃ N : ℕ, ∀ x : AdelicGroupPoints F G,
      ∑' q : Γ, C.indicator (1 : AdelicGroupPoints F G → ℝ≥0∞) ((q : AdelicGroupPoints F G) * x)
        ≤ N := by
  classical
  have hfin := finite_rationalSubgroup_mem (F := F) (G := G) (hC.mul hC.inv)
  refine ⟨hfin.toFinset.card, fun x => ?_⟩
  set S : Set Γ := {q | (q : AdelicGroupPoints F G) * x ∈ C} with hS
  have hsum : ∑' q : Γ, C.indicator (1 : AdelicGroupPoints F G → ℝ≥0∞)
      ((q : AdelicGroupPoints F G) * x) = S.encard := by
    rw [← ENNReal.tsum_set_one,
      show (∑' _ : S, (1 : ℝ≥0∞)) = ∑' q : S, (1 : Γ → ℝ≥0∞) q from rfl, tsum_subtype]
    congr 1
  rw [hsum]
  rcases S.eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
  · rw [h0, Set.encard_empty]
    simp
  · have hinj : Set.InjOn (fun q : Γ => q * q₀⁻¹) S := fun a _ b _ hab => mul_right_cancel hab
    have hmaps : Set.MapsTo (fun q : Γ => q * q₀⁻¹) S
        {q : Γ | (q : AdelicGroupPoints F G) ∈ C * C⁻¹} := by
      intro q hq
      simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, Subgroup.coe_inv]
      refine ⟨(q : AdelicGroupPoints F G) * x, hq, ((q₀ : AdelicGroupPoints F G) * x)⁻¹, ?_, ?_⟩
      · exact Set.inv_mem_inv.mpr hq₀
      · group
    have hle : S.encard ≤ (hfin.toFinset.card : ℕ∞) := by
      calc S.encard ≤ {q : Γ | (q : AdelicGroupPoints F G) ∈ C * C⁻¹}.encard :=
            Set.encard_le_encard_of_injOn hmaps hinj
        _ = hfin.toFinset.card := hfin.encard_eq_coe_toFinset_card
    exact_mod_cast hle

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem tsum_mul_out (f : AdelicGroupPoints F G → ℝ≥0∞) (x : AdelicGroupPoints F G) :
    ∑' q : Γ, f ((q : AdelicGroupPoints F G) * (LeftCosetSpace.mk Γ x).out) =
      ∑' q : Γ, f ((q : AdelicGroupPoints F G) * x) := by
  obtain ⟨q₀, hq₀, hout⟩ := out_mk_eq_rational_mul (F := F) (G := G) x
  rw [hout]
  have := (Equiv.mulRight (⟨q₀, hq₀⟩ : Γ)).tsum_eq (fun q : Γ => f ((q : AdelicGroupPoints F G) * x))
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul] at this
  simpa only [mul_assoc] using this

/-- Unfolding: `∫_{G(𝔸)} f = ∫_{[G]} ∑_{q ∈ G(F)} f(q y.out)`. -/
theorem lintegral_eq_lintegral_tsum_out (f : AdelicGroupPoints F G → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ b, f b ∂(Measure.haar : Measure (AdelicGroupPoints F G)) =
      ∫⁻ y, ∑' q : Γ, f ((q : AdelicGroupPoints F G) * y.out) ∂μQ := by
  have : Countable Γ := LeftCosetSpace.countable_of_isDiscrete _ (isDiscrete_rationalSubgroup F G)
  have hs := LeftCosetSpace.isFundamentalDomain Γ (isDiscrete_rationalSubgroup F G)
    (Measure.haar : Measure (AdelicGroupPoints F G))
  have hF : Measurable fun y : Q => ∑' q : Γ, f ((q : AdelicGroupPoints F G) * y.out) := by
    refine measurable_from_quotient.mpr ?_
    have he : ((fun y : Q => ∑' q : Γ, f ((q : AdelicGroupPoints F G) * y.out)) ∘
        Quotient.mk'') = fun x => ∑' q : Γ, f ((q : AdelicGroupPoints F G) * x) := by
      funext x
      exact tsum_mul_out f x
    rw [he]
    exact Measurable.tsum fun q => hf.comp (measurable_const_mul _)
  rw [rationalQuotientHaarMeasure_eq F G hs, hs.lintegral_eq_tsum'' f, LeftCosetSpace.quotientMeasure,
    lintegral_map hF (LeftCosetSpace.measurable_mk Γ),
    ← lintegral_tsum (f := fun (q : Γ) (x : AdelicGroupPoints F G) => f (q • x))
      fun q => (hf.comp (measurable_const_smul q)).aemeasurable]
  refine lintegral_congr fun x => ?_
  change ∑' q : Γ, f (q • x) = ∑' q : Γ, f ((q : AdelicGroupPoints F G) * (LeftCosetSpace.mk Γ x).out)
  rw [tsum_mul_out f x]
  rfl

/-- On a compact set, the `L²` norm of the pullback of a function on `[G]` is bounded by a fixed
multiple of its `L²` norm on `[G]`. -/
theorem exists_lintegral_compact_pullback_le {K : Set (AdelicGroupPoints F G)} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ h : Q → ℝ≥0∞, Measurable h →
      ∫⁻ b in K, h (LeftCosetSpace.mk Γ b) ∂(Measure.haar : Measure (AdelicGroupPoints F G)) ≤
        N * ∫⁻ y, h y ∂μQ := by
  obtain ⟨N, hN⟩ := exists_tsum_indicator_le (F := F) (G := G) hK
  refine ⟨N, fun h hh => ?_⟩
  have hmeas : Measurable fun b : AdelicGroupPoints F G =>
      K.indicator (fun b => h (LeftCosetSpace.mk Γ b)) b :=
    (hh.comp (LeftCosetSpace.measurable_mk Γ)).indicator hK.measurableSet
  rw [← lintegral_indicator hK.measurableSet, lintegral_eq_lintegral_tsum_out _ hmeas,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)]
  refine lintegral_mono fun y => ?_
  have hrw : ∀ q : Γ, K.indicator (fun b => h (LeftCosetSpace.mk Γ b))
      ((q : AdelicGroupPoints F G) * y.out) =
        K.indicator (1 : AdelicGroupPoints F G → ℝ≥0∞) ((q : AdelicGroupPoints F G) * y.out) *
          h y := by
    intro q
    by_cases hq : (q : AdelicGroupPoints F G) * y.out ∈ K
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Pi.one_apply, one_mul,
        LeftCosetSpace.mk_subgroup_mul]
      exact congrArg h (Quotient.out_eq y)
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, zero_mul]
  simp only [hrw]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (hN y.out) _

/-- `L²` norm on a compact set of a bounded multiple of the pullback of `F ∈ L²([G])`. -/
theorem exists_eLpNorm_compact_pullback_le {K : Set (AdelicGroupPoints F G)} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ (w : AdelicGroupPoints F G → ℂ) (S : ℝ), Measurable w → 0 ≤ S →
      (∀ b ∈ K, ‖w b‖ ≤ S) → ∀ Fv : Lp ℂ 2 μQ,
        eLpNorm (K.indicator fun b => w b * Fv (LeftCosetSpace.mk Γ b)) 2
            (Measure.haar : Measure (AdelicGroupPoints F G)) ≤
          (ENNReal.ofReal S ^ (2 : ℝ) * N) ^ (1 / 2 : ℝ) * eLpNorm Fv 2 μQ := by
  obtain ⟨N, hN⟩ := exists_lintegral_compact_pullback_le (F := F) (G := G) hK
  refine ⟨N, fun w S hw hS hwS Fv => ?_⟩
  have hFm : Measurable (Fv : Q → ℂ) := (Lp.stronglyMeasurable Fv).measurable
  have hvm : Measurable (K.indicator fun b => w b * Fv (LeftCosetSpace.mk Γ b)) :=
    (hw.mul (hFm.comp (LeftCosetSpace.measurable_mk Γ))).indicator hK.measurableSet
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hvm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable Fv)]
  simp only [ENNReal.toReal_ofNat]
  have hlin : ∫⁻ b, ‖(K.indicator fun b => w b * Fv (LeftCosetSpace.mk Γ b)) b‖ₑ ^ (2 : ℝ)
        ∂(Measure.haar : Measure (AdelicGroupPoints F G)) ≤
      (ENNReal.ofReal S ^ (2 : ℝ) * N) * ∫⁻ y, ‖Fv y‖ₑ ^ (2 : ℝ) ∂μQ := by
    have h1 : (fun b => ‖(K.indicator fun b => w b * Fv (LeftCosetSpace.mk Γ b)) b‖ₑ ^ (2 : ℝ)) =
        K.indicator fun b => ‖w b * Fv (LeftCosetSpace.mk Γ b)‖ₑ ^ (2 : ℝ) := by
      funext b
      by_cases hb : b ∈ K
      · simp [Set.indicator_of_mem hb]
      · simp [Set.indicator_of_notMem hb]
    rw [h1, lintegral_indicator hK.measurableSet]
    calc ∫⁻ b in K, ‖w b * Fv (LeftCosetSpace.mk Γ b)‖ₑ ^ (2 : ℝ)
          ∂(Measure.haar : Measure (AdelicGroupPoints F G))
        ≤ ∫⁻ b in K, ENNReal.ofReal S ^ (2 : ℝ) * ‖Fv (LeftCosetSpace.mk Γ b)‖ₑ ^ (2 : ℝ)
          ∂(Measure.haar : Measure (AdelicGroupPoints F G)) := by
          refine setLIntegral_mono' hK.measurableSet fun b hb => ?_
          rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hwS b hb)
      _ = ENNReal.ofReal S ^ (2 : ℝ) * ∫⁻ b in K, ‖Fv (LeftCosetSpace.mk Γ b)‖ₑ ^ (2 : ℝ)
          ∂(Measure.haar : Measure (AdelicGroupPoints F G)) :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal S ^ (2 : ℝ) * (N * ∫⁻ y, ‖Fv y‖ₑ ^ (2 : ℝ) ∂μQ) := by
          gcongr
          exact hN (fun y => ‖Fv y‖ₑ ^ (2 : ℝ)) (hFm.enorm.pow_const _)
      _ = _ := by ring
  calc (∫⁻ b, ‖(K.indicator fun b => w b * Fv (LeftCosetSpace.mk Γ b)) b‖ₑ ^ (2 : ℝ)
        ∂(Measure.haar : Measure (AdelicGroupPoints F G))) ^ (1 / 2 : ℝ)
      ≤ ((ENNReal.ofReal S ^ (2 : ℝ) * N) * ∫⁻ y, ‖Fv y‖ₑ ^ (2 : ℝ) ∂μQ) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hlin (by norm_num)
    _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The number of `q ∈ G(F)` with `q x ∈ C` is at most the number of `q ∈ G(F) ∩ C C⁻¹`. -/
theorem tsum_indicator_le_encard (C : Set (AdelicGroupPoints F G)) (x : AdelicGroupPoints F G) :
    ∑' q : Γ, C.indicator (1 : AdelicGroupPoints F G → ℝ≥0∞) ((q : AdelicGroupPoints F G) * x)
      ≤ (({q : Γ | (q : AdelicGroupPoints F G) ∈ C * C⁻¹}.encard : ℕ∞) : ℝ≥0∞) := by
  classical
  set S : Set Γ := {q | (q : AdelicGroupPoints F G) * x ∈ C} with hS
  have hsum : ∑' q : Γ, C.indicator (1 : AdelicGroupPoints F G → ℝ≥0∞)
      ((q : AdelicGroupPoints F G) * x) = S.encard := by
    rw [← ENNReal.tsum_set_one,
      show (∑' _ : S, (1 : ℝ≥0∞)) = ∑' q : S, (1 : Γ → ℝ≥0∞) q from rfl, tsum_subtype]
    congr 1
  rw [hsum]
  rcases S.eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
  · rw [h0, Set.encard_empty]
    simp
  · have hinj : Set.InjOn (fun q : Γ => q * q₀⁻¹) S := fun a _ b _ hab => mul_right_cancel hab
    have hmaps : Set.MapsTo (fun q : Γ => q * q₀⁻¹) S
        {q : Γ | (q : AdelicGroupPoints F G) ∈ C * C⁻¹} := by
      intro q hq
      simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, Subgroup.coe_inv]
      refine ⟨(q : AdelicGroupPoints F G) * x, hq, ((q₀ : AdelicGroupPoints F G) * x)⁻¹, ?_, ?_⟩
      · exact Set.inv_mem_inv.mpr hq₀
      · group
    exact_mod_cast Set.encard_le_encard_of_injOn hmaps hinj

/-- Pullback bound on a measurable set `C` with the explicit count of `G(F) ∩ C C⁻¹`. -/
theorem lintegral_pullback_le_encard {C : Set (AdelicGroupPoints F G)} (hC : MeasurableSet C)
    (h : Q → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ b in C, h (LeftCosetSpace.mk Γ b) ∂(Measure.haar : Measure (AdelicGroupPoints F G)) ≤
      (({q : Γ | (q : AdelicGroupPoints F G) ∈ C * C⁻¹}.encard : ℕ∞) : ℝ≥0∞) *
        ∫⁻ y, h y ∂μQ := by
  have hmeas : Measurable fun b : AdelicGroupPoints F G =>
      C.indicator (fun b => h (LeftCosetSpace.mk Γ b)) b :=
    (hh.comp (LeftCosetSpace.measurable_mk Γ)).indicator hC
  rw [← lintegral_indicator hC, lintegral_eq_lintegral_tsum_out _ hmeas,
    ← lintegral_const_mul _ hh]
  refine lintegral_mono fun y => ?_
  have hrw : ∀ q : Γ, C.indicator (fun b => h (LeftCosetSpace.mk Γ b))
      ((q : AdelicGroupPoints F G) * y.out) =
        C.indicator (1 : AdelicGroupPoints F G → ℝ≥0∞) ((q : AdelicGroupPoints F G) * y.out) *
          h y := by
    intro q
    by_cases hq : (q : AdelicGroupPoints F G) * y.out ∈ C
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Pi.one_apply, one_mul,
        LeftCosetSpace.mk_subgroup_mul]
      exact congrArg h (Quotient.out_eq y)
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, zero_mul]
  simp only [hrw]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (tsum_indicator_le_encard C y.out) _

/-- `L²` bound of the pullback on a measurable set `C`, with the count of `G(F) ∩ C C⁻¹`. -/
theorem eLpNorm_pullback_le_encard {C : Set (AdelicGroupPoints F G)} (hC : MeasurableSet C)
    (Fv : Lp ℂ 2 μQ) :
    eLpNorm (C.indicator fun b => Fv (LeftCosetSpace.mk Γ b)) 2
        (Measure.haar : Measure (AdelicGroupPoints F G)) ≤
      ((({q : Γ | (q : AdelicGroupPoints F G) ∈ C * C⁻¹}.encard : ℕ∞) : ℝ≥0∞)) ^ (1 / 2 : ℝ) *
        eLpNorm Fv 2 μQ := by
  have hFm : Measurable (Fv : Q → ℂ) := (Lp.stronglyMeasurable Fv).measurable
  have hvm : Measurable (C.indicator fun b => Fv (LeftCosetSpace.mk Γ b)) :=
    (hFm.comp (LeftCosetSpace.measurable_mk Γ)).indicator hC
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hvm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable Fv)]
  simp only [ENNReal.toReal_ofNat]
  have h1 : (fun b => ‖(C.indicator fun b => Fv (LeftCosetSpace.mk Γ b)) b‖ₑ ^ (2 : ℝ)) =
      C.indicator fun b => ‖Fv (LeftCosetSpace.mk Γ b)‖ₑ ^ (2 : ℝ) := by
    funext b
    by_cases hb : b ∈ C
    · simp [Set.indicator_of_mem hb]
    · simp [Set.indicator_of_notMem hb]
  rw [h1, lintegral_indicator hC]
  calc (∫⁻ b in C, ‖Fv (LeftCosetSpace.mk Γ b)‖ₑ ^ (2 : ℝ)
        ∂(Measure.haar : Measure (AdelicGroupPoints F G))) ^ (1 / 2 : ℝ)
      ≤ ((({q : Γ | (q : AdelicGroupPoints F G) ∈ C * C⁻¹}.encard : ℕ∞) : ℝ≥0∞) *
          ∫⁻ y, ‖Fv y‖ₑ ^ (2 : ℝ) ∂μQ) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (lintegral_pullback_le_encard hC _ (hFm.enorm.pow_const _))
          (by norm_num)
    _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

end Langlands.Global
