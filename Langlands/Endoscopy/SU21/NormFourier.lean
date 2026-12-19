import Langlands.Endoscopy.SU21.NormGauss
import Langlands.Endoscopy.TateRecoveryHaar
import Langlands.Endoscopy.TateRecoveryPadicZeta
import Langlands.HarmonicAnalysis.ScalarFourierClosureProof
import Langlands.HarmonicAnalysis.CharacterTransport

/-! # Fourier transforms of test functions pulled back along the norm -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.HarmonicAnalysis Langlands.LocalClassField
open scoped NNReal ENNReal Topology

namespace Langlands.Endoscopy.SU21.NormInduction

universe u v

section Ball

variable {q : ℕ} [Fact q.Prime] {K : PadicField.{u} q} (T : K.TopologicalData)

/-- The closed ball `{x : |x - t| ≤ δ}` for the normalized absolute value. -/
def normBall (t : K.Carrier) (δ : ℝ) : Set K.Carrier := {x | T.normalizedAbs (x - t) ≤ δ}

theorem isClopen_normBall (t : K.Carrier) {δ : ℝ} (hδ : 0 < δ) :
    letI := T.topology
    IsClopen (normBall T t δ) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have hc : ∀ x₀ : K.Carrier, Continuous fun x : K.Carrier => T.normalizedAbs (x - x₀) :=
    fun x₀ => T.continuous_normalizedAbs.comp (continuous_id.sub continuous_const)
  refine ⟨isClosed_le (hc t) continuous_const, ?_⟩
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨{y | T.normalizedAbs (y - x) < δ}, ?_, isOpen_lt (hc x) continuous_const, ?_⟩
  · intro y hy
    have h := T.normalizedAbs_add_le_max (y - x) (x - t)
    rw [sub_add_sub_cancel] at h
    exact h.trans (max_le hy.le hx)
  · show T.normalizedAbs (x - x) < δ
    rw [sub_self, T.normalizedAbs_zero]
    exact hδ

theorem isCompact_normBall (t : K.Carrier) (δ : ℝ) :
    letI := T.topology
    IsCompact (normBall T t δ) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  refine (Whittaker.JPSDilationAssembly.isCompact_le T (max δ (T.normalizedAbs t))).of_isClosed_subset
    (isClosed_le (T.continuous_normalizedAbs.comp (continuous_id.sub continuous_const))
      continuous_const) ?_
  intro x hx
  have h := T.normalizedAbs_add_le_max (x - t) t
  rw [sub_add_cancel] at h
  exact h.trans (max_le_max hx le_rfl)

/-- The indicator of a closed ball of positive radius is a Schwartz–Bruhat function. -/
theorem normBall_indicator_mem (t : K.Carrier) {δ : ℝ} (hδ : 0 < δ) :
    letI := T.topology
    (normBall T t δ).indicator 1 ∈ schwartzBruhatSubmodule K.Carrier := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := LocalFieldTopology.t2Space K.Carrier
  refine ⟨?_, HasCompactSupport.intro (isCompact_normBall T t δ)
    (fun x hx => Set.indicator_of_notMem hx _)⟩
  exact ((LocallyConstant.const K.Carrier (1 : ℂ)).indicator
    (isClopen_normBall T t hδ)).isLocallyConstant

/-- On the ball of radius `|t| q^(-k)` about `t ≠ 0` (with `k ≥ 1`), every point `x` is nonzero,
has `|x| = |t|`, and has the same value as `t` under every quasicharacter of conductor
at most `k`. -/
theorem mem_normBall_unit {k : ℕ} (hk : 1 ≤ k) {t : K.Carrier} (ht : t ≠ 0) {x : K.Carrier}
    (hx : x ∈ normBall T t (T.normalizedAbs t * (T.residueCardinality : ℝ) ^ (-(k : ℤ)))) :
    x ≠ 0 ∧ T.normalizedAbs x = T.normalizedAbs t ∧
      ∀ χ : @Quasicharacter K.Carrier _ T.topology, T.multiplicativeConductor χ ≤ k →
        LocalFactor.PadicAbelian.characterExtension T χ x =
          LocalFactor.PadicAbelian.characterExtension T χ t := by
  have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
  have htpos := T.normalizedAbs_pos ht
  have hqk : (T.residueCardinality : ℝ) ^ (-(k : ℤ)) < 1 :=
    zpow_lt_one_of_neg₀ hq (by omega)
  have hlt : T.normalizedAbs (x - t) < T.normalizedAbs t :=
    lt_of_le_of_lt hx (mul_lt_of_lt_one_right htpos hqk)
  have habs : T.normalizedAbs x = T.normalizedAbs t := by
    have h := normalizedAbs_add_eq_of_lt T hlt
    rwa [add_sub_cancel] at h
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, T.normalizedAbs_zero] at habs
    exact htpos.ne habs
  refine ⟨hx0, habs, fun χ hχ => ?_⟩
  set v := (x - t) / t
  have hv1 : T.normalizedAbs v < 1 := by
    rw [normalizedAbs_div, div_lt_one htpos]
    exact hlt
  have hvk : T.normalizedAbs v ≤ (T.residueCardinality : ℝ) ^ (-(k : ℤ)) := by
    rw [normalizedAbs_div, div_le_iff₀ htpos, mul_comm]
    exact hx
  have hu0 : 1 + v ≠ 0 := by
    intro h
    have h' : v = -1 := by linear_combination h
    rw [h', normalizedAbs_neg, T.normalizedAbs_one] at hv1
    exact lt_irrefl _ hv1
  have hmem := one_add_mem_principalUnits T hv1 hvk hu0
  have hχ1 : χ (Units.mk0 (1 + v) hu0) = 1 :=
    (T.multiplicativeTrivialAt_iff_conductor_le χ k).2 hχ _ hmem
  have hxt : x = t * (1 + v) := by
    simp only [v]
    field_simp
    ring
  rw [hxt, characterExtension_mul T χ, ← Units.val_mk0 hu0,
    LocalFactor.PadicAbelian.characterExtension_unit, hχ1, Units.val_one, mul_one]

end Ball

section BallMeasure

variable {q : ℕ} [Fact q.Prime] {K : PadicField.{u} q}

/-- The zeta integral of the indicator of a small ball about `t ≠ 0`. -/
theorem zeta_normBall (T : K.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := borel K.Carrier
    ∀ (μ : AdditiveHaarMeasure K.Carrier) (χ : Quasicharacter K.Carrier) (k : ℕ), 1 ≤ k →
      T.multiplicativeConductor χ ≤ k → ∀ t : K.Carrier, t ≠ 0 → ∀ s : ℂ,
        LocalFactor.PadicAbelian.zeta T μ.measure
            ((normBall T t (T.normalizedAbs t * (T.residueCardinality : ℝ) ^ (-(k : ℤ)))).indicator
              1) χ s =
          μ.measure.real (normBall T t (T.normalizedAbs t *
              (T.residueCardinality : ℝ) ^ (-(k : ℤ)))) *
            (LocalFactor.PadicAbelian.characterExtension T χ t *
              Complex.exp ((s - 1) * (Real.log (T.normalizedAbs t) : ℂ))) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel K.Carrier
  have : BorelSpace K.Carrier := ⟨rfl⟩
  intro μ χ k hk hχ t ht s
  classical
  set S := normBall T t (T.normalizedAbs t * (T.residueCardinality : ℝ) ^ (-(k : ℤ)))
  have hSm : MeasurableSet S :=
    (isClosed_le (T.continuous_normalizedAbs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have hpt : LocalFactor.PadicAbelian.zetaIntegrand T (S.indicator 1) χ s =
      S.indicator (fun _ => LocalFactor.PadicAbelian.characterExtension T χ t *
        Complex.exp ((s - 1) * (Real.log (T.normalizedAbs t) : ℂ))) := by
    funext x
    by_cases hx : x ∈ S
    · obtain ⟨hx0, habs, hχx⟩ := mem_normBall_unit T hk ht hx
      simp only [LocalFactor.PadicAbelian.zetaIntegrand, hx0, ite_false,
        Set.indicator_of_mem hx, Pi.one_apply, one_mul, hχx χ hχ, habs]
    · simp [LocalFactor.PadicAbelian.zetaIntegrand, Set.indicator_of_notMem hx]
  rw [LocalFactor.PadicAbelian.zeta, hpt, integral_indicator_const _ hSm, Complex.real_smul]

end BallMeasure

section Inversion

variable {q : ℕ} [Fact q.Prime] {K : PadicField.{u} q}

private theorem cexp_neg_two_log {a : ℝ} (ha : 0 < a) :
    Complex.exp (((-1 : ℂ) - 1) * (Real.log a : ℂ)) = ((a : ℂ)⁻¹) ^ 2 := by
  have h : ((-1 : ℂ) - 1) * (Real.log a : ℂ) = ((Real.log ((a⁻¹) ^ 2) : ℝ) : ℂ) := by
    rw [Real.log_pow, Real.log_inv]
    push_cast
    ring
  rw [h, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
  push_cast
  ring

/-- Change of variables under inversion: `∫ H(x⁻¹) dx = ∫ |y|⁻² H(y) dy` for an additive Haar
measure on a `p`-adic field. -/
theorem integral_comp_inv (T : K.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := borel K.Carrier
    ∀ (μ : AdditiveHaarMeasure K.Carrier) (H : K.Carrier → ℂ),
      ∫ x, H x⁻¹ ∂μ.measure = ∫ y, ((T.normalizedAbs y : ℂ)⁻¹) ^ 2 * H y ∂μ.measure := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel K.Carrier
  have : BorelSpace K.Carrier := ⟨rfl⟩
  let : MeasurableSpace K.Carrierˣ := borel K.Carrierˣ
  have : BorelSpace K.Carrierˣ := ⟨rfl⟩
  have := LocalFieldTopology.t2Space K.Carrier
  have := LocalFieldTopology.secondCountableTopology K.Carrier
  have : SecondCountableTopology K.Carrierˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K.Carrier)).isInducing.secondCountableTopology
  have := LocalFieldTopology.units_locallyCompactSpace K.Carrier
  have := LinearHaarScaling.Internal.nhdsNE_neBot (F := K.Carrier)
  intro μ H
  classical
  set ν := TateRecovery.multiplicativeMeasure μ with hνdef
  have hν : ν.IsHaarMeasure := TateRecovery.multiplicativeHaar K.Carrier μ
  have hreg : ν.Regular := by
    obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : K.Carrierˣ)
    exact regular_of_isMulLeftInvariant hC ⟨1, mem_interior_iff_mem_nhds.2 hC1⟩
      hC.measure_lt_top.ne
  have hinv : ν.IsInvInvariant := IsHaarMeasure.isInvInvariant_of_regular ν
  have habs : ∀ x : K.Carrier, LocalField.residueNormalizedAbsoluteValue K.Carrier x =
      T.normalizedAbs x := fun x => T.residueNormalizedAbsoluteValue_eq_normalizedAbs x
  -- the first additive comparison, at `s = 1`
  set g₁ : K.Carrier → ℂ := fun x => if x = 0 then 0 else H x⁻¹ with hg₁def
  have h₁ := (TateRecovery.tateIntegral_to_additive μ (fun x => H x⁻¹) 1 1 g₁
    (by simp [g₁]) (fun x => by
      simp [g₁, TateRecovery.tateIntegrand, TateRecovery.absPower, x.ne_zero])).2
  have hμ0 : μ.measure {0} = 0 := measure_singleton 0
  have hg₁ : ∫ x, g₁ x ∂μ.measure = ∫ x, H x⁻¹ ∂μ.measure := by
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ0] with x hx
    simp only [g₁]
    exact ite_eq_right_iff.mpr (fun h => absurd h hx)
  -- the second additive comparison, at `s = -1`
  set g₂ : K.Carrier → ℂ := fun y => ((T.normalizedAbs y : ℂ)⁻¹) ^ 2 * H y with hg₂def
  have h₂ := (TateRecovery.tateIntegral_to_additive μ H 1 (-1) g₂
    (by simp [g₂, T.normalizedAbs_zero]) (fun x => by
      simp only [g₂, TateRecovery.tateIntegrand, TateRecovery.absPower, habs]
      rw [cexp_neg_two_log (T.normalizedAbs_pos x.ne_zero)]
      simp [mul_comm])).2
  -- inversion on the multiplicative group
  have hpt : (fun x : K.Carrierˣ =>
      TateRecovery.tateIntegrand (fun x => H x⁻¹) 1 1 x) =
      fun x => TateRecovery.tateIntegrand H 1 (-1) x⁻¹ := by
    funext x
    have hx := (LocalField.residueNormalizedAbsoluteValue K.Carrier).pos x.ne_zero
    simp only [TateRecovery.tateIntegrand, TateRecovery.absPower, Units.val_inv_eq_inv_val,
      map_inv₀, Real.log_inv, ContinuousMonoidHom.coe_one, Pi.one_apply, Units.val_one, mul_one]
    push_cast
    ring_nf
  rw [← hg₁, ← h₁, hpt, integral_inv_eq_self (fun x => TateRecovery.tateIntegrand H 1 (-1) x) ν,
    h₂]

end Inversion

section BallInverse

variable {q : ℕ} [Fact q.Prime] {K : PadicField.{u} q} (T : K.TopologicalData)

theorem normalizedAbs_inv (x : K.Carrier) : T.normalizedAbs x⁻¹ = (T.normalizedAbs x)⁻¹ := by
  rw [inv_eq_one_div, normalizedAbs_div, T.normalizedAbs_one, one_div]

theorem neg_mem_normBall_iff (t y : K.Carrier) (δ : ℝ) :
    -y ∈ normBall T t δ ↔ y ∈ normBall T (-t) δ := by
  show T.normalizedAbs (-y - t) ≤ δ ↔ T.normalizedAbs (y - -t) ≤ δ
  rw [show -y - t = -(y - -t) by ring, normalizedAbs_neg]

/-- Inversion maps the ball of radius `|t| q^(-k)` about `t ≠ 0` onto the ball of radius
`|t⁻¹| q^(-k)` about `t⁻¹` (for `k ≥ 1`). -/
theorem inv_mem_normBall_iff {k : ℕ} (hk : 1 ≤ k) {t : K.Carrier} (ht : t ≠ 0) (y : K.Carrier) :
    y⁻¹ ∈ normBall T t (T.normalizedAbs t * (T.residueCardinality : ℝ) ^ (-(k : ℤ))) ↔
      y ∈ normBall T t⁻¹ (T.normalizedAbs t⁻¹ * (T.residueCardinality : ℝ) ^ (-(k : ℤ))) := by
  set Q : ℝ := (T.residueCardinality : ℝ) ^ (-(k : ℤ))
  have htpos := T.normalizedAbs_pos ht
  have hinv : 0 < (T.normalizedAbs t)⁻¹ := inv_pos.2 htpos
  constructor
  · intro hy
    obtain ⟨hy0, habs, -⟩ := mem_normBall_unit T hk ht hy
    have hy0' : y ≠ 0 := fun h => hy0 (by rw [h, inv_zero])
    have hyabs : T.normalizedAbs y = (T.normalizedAbs t)⁻¹ := by
      rw [normalizedAbs_inv] at habs
      rw [← habs, inv_inv]
    show T.normalizedAbs (y - t⁻¹) ≤ T.normalizedAbs t⁻¹ * Q
    have he : y - t⁻¹ = -((y⁻¹ - t) * y * t⁻¹) := by field_simp; ring
    rw [he, normalizedAbs_neg, T.normalizedAbs_mul, T.normalizedAbs_mul, hyabs, normalizedAbs_inv]
    have hy' : T.normalizedAbs (y⁻¹ - t) ≤ T.normalizedAbs t * Q := hy
    calc T.normalizedAbs (y⁻¹ - t) * (T.normalizedAbs t)⁻¹ * (T.normalizedAbs t)⁻¹
        ≤ T.normalizedAbs t * Q * (T.normalizedAbs t)⁻¹ * (T.normalizedAbs t)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy' hinv.le) hinv.le
      _ = (T.normalizedAbs t)⁻¹ * Q := by field_simp
  · intro hy
    have ht' : t⁻¹ ≠ 0 := inv_ne_zero ht
    obtain ⟨hy0, habs, -⟩ := mem_normBall_unit T hk ht' hy
    rw [normalizedAbs_inv] at habs
    show T.normalizedAbs (y⁻¹ - t) ≤ T.normalizedAbs t * Q
    have he : y⁻¹ - t = -((y - t⁻¹) * t * y⁻¹) := by field_simp; ring
    rw [he, normalizedAbs_neg, T.normalizedAbs_mul, T.normalizedAbs_mul, normalizedAbs_inv, habs,
      inv_inv]
    have hy' : T.normalizedAbs (y - t⁻¹) ≤ (T.normalizedAbs t)⁻¹ * Q := by
      have h := hy
      simp only [normBall, Set.mem_ofPred_eq, normalizedAbs_inv] at h
      exact h
    calc T.normalizedAbs (y - t⁻¹) * T.normalizedAbs t * T.normalizedAbs t
        ≤ (T.normalizedAbs t)⁻¹ * Q * T.normalizedAbs t * T.normalizedAbs t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy' htpos.le) htpos.le
      _ = T.normalizedAbs t * Q := by field_simp

/-- A compactly supported function vanishes outside some closed ball. -/
theorem exists_bound_of_hasCompactSupport :
    letI := T.topology
    ∀ φ : K.Carrier → ℂ, HasCompactSupport φ →
      ∃ R : ℝ, ∀ y, R < T.normalizedAbs y → φ y = 0 := by
  let := T.topology
  intro φ hφ
  obtain ⟨R, hR⟩ := hφ.isCompact.bddAbove_image T.continuous_normalizedAbs.continuousOn
  refine ⟨R, fun y hy => image_eq_zero_of_notMem_tsupport fun hy' => ?_⟩
  exact absurd (hR ⟨y, hy', rfl⟩) (not_le.2 hy)

end BallInverse

section Extension

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : PadicField.{v} p}
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [Algebra.IsQuadraticExtension F.Carrier E.Carrier]

omit [Algebra.IsQuadraticExtension F.Carrier E.Carrier] in
/-- A Schwartz–Bruhat function on `F` composed with the norm is Schwartz–Bruhat on `E`. -/
theorem comp_norm_mem (TF : F.TopologicalData) (TE : E.TopologicalData) :
    letI := TF.topology
    letI := TE.topology
    letI := TF.valuativeRel
    letI := TE.valuativeRel
    letI := TF.localField
    letI := TE.localField
    letI : FiniteDimensional F.Carrier E.Carrier :=
      Module.Finite.right (Padic p) F.Carrier E.Carrier
    ∀ [IsModuleTopology F.Carrier E.Carrier] (φ : F.Carrier → ℂ),
      φ ∈ schwartzBruhatSubmodule F.Carrier →
        (fun z => φ (Algebra.norm F.Carrier z)) ∈ schwartzBruhatSubmodule E.Carrier := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  intro _ φ hφ
  obtain ⟨R, hR⟩ := exists_bound_of_hasCompactSupport TF φ hφ.2
  refine ⟨hφ.1.comp_continuous continuous_algebraNorm,
    HasCompactSupport.intro (Whittaker.JPSDilationAssembly.isCompact_le TE R) fun z hz => hR _ ?_⟩
  rw [normalizedAbs_relative_norm F E TF TE]
  exact lt_of_not_ge hz

/-- **The Fourier transform of a norm pullback.** There is a constant `c` (the one of
`gauss_E`) such that, for `f` the indicator of the ball of radius `|t| q^(-k)` about `t ≠ 0`
(with `k ≥ 1` at least the conductor of `η`), the `ψ ∘ Tr`-Fourier transform of `f̂ ∘ N` is
`c η(t) |t| · ĥ ∘ N`, where `h` is the indicator of the ball of radius `|t⁻¹| q^(-k)` about
`-t⁻¹`. -/
theorem fourier_comp_norm (TF : F.TopologicalData) (TE : E.TopologicalData) :
    letI := TF.topology
    letI := TE.topology
    letI := TF.valuativeRel
    letI := TE.valuativeRel
    letI := TF.localField
    letI := TE.localField
    letI : FiniteDimensional F.Carrier E.Carrier :=
      Module.Finite.right (Padic p) F.Carrier E.Carrier
    letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
    letI := borel F.Carrier
    letI := borel E.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    ∀ [IsModuleTopology F.Carrier E.Carrier] (η : Quasicharacter F.Carrier)
      (ψ : UnitaryAdditiveCharacter F.Carrier)
      (μF : AdditiveHaarMeasure F.Carrier) (μE : AdditiveHaarMeasure E.Carrier),
      IsNormSign E.Carrier η → IsSelfDual ψ μF →
      ∃ c : ℂ, ∀ k : ℕ, 1 ≤ k → TF.multiplicativeConductor η ≤ k →
        ∀ t : F.Carrier, t ≠ 0 → ∀ w : E.Carrier,
          fourierIntegral (TF.traceCharacter TE ψ) μE
              (fun z => fourierIntegral ψ μF
                ((normBall TF t (TF.normalizedAbs t *
                  (TF.residueCardinality : ℝ) ^ (-(k : ℤ)))).indicator 1)
                (Algebra.norm F.Carrier z)) w =
            c * LocalFactor.PadicAbelian.characterExtension TF η t * (TF.normalizedAbs t : ℂ) *
              fourierIntegral ψ μF
                ((normBall TF (-t⁻¹) (TF.normalizedAbs t⁻¹ *
                  (TF.residueCardinality : ℝ) ^ (-(k : ℤ)))).indicator 1)
                (Algebra.norm F.Carrier w) := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := borel F.Carrier
  let := borel E.Carrier
  have : BorelSpace F.Carrier := ⟨rfl⟩
  have : BorelSpace E.Carrier := ⟨rfl⟩
  have := LocalFieldTopology.t2Space F.Carrier
  have := LocalFieldTopology.t2Space E.Carrier
  intro _ η ψ μF μE hη hself
  obtain ⟨c, R₀, hR₀, hgauss⟩ := gauss_E TF TE η ψ μF μE hη
  refine ⟨c, fun k hk hηk t ht w => ?_⟩
  classical
  set Q : ℝ := (TF.residueCardinality : ℝ) ^ (-(k : ℤ)) with hQ
  have hq : (1 : ℝ) < TF.residueCardinality := by exact_mod_cast TF.residueCardinality_gt_one
  have hQpos : 0 < Q := zpow_pos (by linarith) _
  have htpos := TF.normalizedAbs_pos ht
  set B := normBall TF t (TF.normalizedAbs t * Q) with hB
  set B' := normBall TF (-t⁻¹) (TF.normalizedAbs t⁻¹ * Q) with hB'
  set B'' := normBall TF t⁻¹ (TF.normalizedAbs t⁻¹ * Q) with hB''
  -- the Fourier transform of the ball indicator vanishes outside a ball
  obtain ⟨g, hg⟩ := (scalarFourierClosure F.Carrier ψ μF hself).2
    ⟨B.indicator 1, normBall_indicator_mem TF t (mul_pos htpos hQpos)⟩
  obtain ⟨R, hR⟩ := exists_bound_of_hasCompactSupport TF (g : F.Carrier → ℂ) g.2.2
  have hfR : ∀ y, R < TF.normalizedAbs y → fourierIntegral ψ μF (B.indicator 1) y = 0 :=
    fun y hy => (hg y).symm.trans (hR y hy)
  -- a radius large enough for the support and for the Gauss integral
  set ρ : ℝ := max (max R (R₀ / TF.normalizedAbs t))
    (TE.normalizedAbs w / TF.normalizedAbs t ^ 2) + 1 with hρ
  have hρR : R < ρ := by
    have := le_max_left R (R₀ / TF.normalizedAbs t)
    have := le_max_left (max R (R₀ / TF.normalizedAbs t))
      (TE.normalizedAbs w / TF.normalizedAbs t ^ 2)
    linarith
  have hρ0 : R₀ ≤ ρ * TF.normalizedAbs t := by
    have h1 := le_max_right R (R₀ / TF.normalizedAbs t)
    have h2 := le_max_left (max R (R₀ / TF.normalizedAbs t))
      (TE.normalizedAbs w / TF.normalizedAbs t ^ 2)
    have h3 : R₀ / TF.normalizedAbs t ≤ ρ := by linarith
    rwa [div_le_iff₀ htpos] at h3
  have hρw : TE.normalizedAbs w ≤ ρ * TF.normalizedAbs t ^ 2 := by
    have h2 := le_max_right (max R (R₀ / TF.normalizedAbs t))
      (TE.normalizedAbs w / TF.normalizedAbs t ^ 2)
    have h3 : TE.normalizedAbs w / TF.normalizedAbs t ^ 2 ≤ ρ := by linarith
    rwa [div_le_iff₀ (by positivity)] at h3
  have hρpos : 0 < ρ := lt_of_lt_of_le (div_pos hR₀ htpos)
    (by have := le_max_right R (R₀ / TF.normalizedAbs t)
        have := le_max_left (max R (R₀ / TF.normalizedAbs t))
          (TE.normalizedAbs w / TF.normalizedAbs t ^ 2)
        linarith)
  set D := {z : E.Carrier | TE.normalizedAbs z ≤ ρ} with hD
  have hDball : normBall TE 0 ρ = D := by
    ext z
    simp only [normBall, sub_zero, D, Set.mem_ofPred_eq]
  have hDc : Continuous (D.indicator (1 : E.Carrier → ℂ)) := by
    rw [← hDball]
    exact ((LocallyConstant.const E.Carrier (1 : ℂ)).indicator
      (isClopen_normBall TE 0 hρpos)).continuous
  have hBc : Continuous (B.indicator (1 : F.Carrier → ℂ)) :=
    ((LocallyConstant.const F.Carrier (1 : ℂ)).indicator
      (isClopen_normBall TF t (mul_pos htpos hQpos))).continuous
  have hTr : Continuous (Algebra.trace F.Carrier E.Carrier : E.Carrier → F.Carrier) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.trace F.Carrier E.Carrier)
  have hN : Continuous (Algebra.norm F.Carrier : E.Carrier → F.Carrier) := continuous_algebraNorm
  -- the two-variable integrand
  set Fn : E.Carrier → F.Carrier → ℂ := fun z x =>
    D.indicator 1 z * B.indicator 1 x *
      (ψ.complex (Algebra.trace F.Carrier E.Carrier (z * w)) *
        ψ.complex (x * Algebra.norm F.Carrier z)) with hFn
  have hstep1 : fourierIntegral (TF.traceCharacter TE ψ) μE
      (fun z => fourierIntegral ψ μF (B.indicator 1) (Algebra.norm F.Carrier z)) w =
      ∫ z, ∫ x, Fn z x ∂μF.measure ∂μE.measure := by
    unfold fourierIntegral
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ D
    · simp only [Fn, Set.indicator_of_mem hz, Pi.one_apply, one_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [UnitaryAdditiveCharacter.complex_apply,
        PadicField.TopologicalData.traceCharacter_apply]
      ring
    · have hzR : R < TF.normalizedAbs (Algebra.norm F.Carrier z) := by
        rw [normalizedAbs_relative_norm F E TF TE]
        exact lt_trans hρR (lt_of_not_ge hz)
      have h0 := hfR _ hzR
      unfold fourierIntegral at h0
      simp only [Fn, Set.indicator_of_notMem hz, zero_mul, integral_zero]
      rw [h0, mul_zero]
  have hcont : Continuous (Function.uncurry Fn) := by
    refine ((hDc.comp continuous_fst).mul (hBc.comp continuous_snd)).mul
      ((ψ.continuous_complex.comp (hTr.comp (continuous_fst.mul continuous_const))).mul
        (ψ.continuous_complex.comp (continuous_snd.mul (hN.comp continuous_fst))))
  have hsupp : HasCompactSupport (Function.uncurry Fn) := by
    refine HasCompactSupport.intro ((Whittaker.JPSDilationAssembly.isCompact_le TE ρ).prod
      (isCompact_normBall TF t (TF.normalizedAbs t * Q))) fun zx hzx => ?_
    rw [Set.mem_prod, not_and_or] at hzx
    rcases hzx with h | h
    · have h' : zx.1 ∉ D := h
      simp only [Function.uncurry, Fn]
      rw [Set.indicator_of_notMem h', zero_mul, zero_mul]
    · have h' : zx.2 ∉ B := h
      simp only [Function.uncurry, Fn]
      rw [Set.indicator_of_notMem h', mul_zero, zero_mul]
  have hswap := integral_integral_swap_of_hasCompactSupport hcont hsupp
    (μ := μE.measure) (ν := μF.measure)
  -- the inner integral is a quadratic Gauss integral
  have hinner : ∀ x, ∫ z, Fn z x ∂μE.measure =
      (c * LocalFactor.PadicAbelian.characterExtension TF η t *
        ((TF.normalizedAbs t)⁻¹ : ℂ)) *
        (B.indicator 1 x * ψ.complex (-(Algebra.norm F.Carrier w * x⁻¹))) := by
    intro x
    by_cases hx : x ∈ B
    · obtain ⟨hx0, habs, hχ⟩ := mem_normBall_unit TF hk ht hx
      have hpt : (fun z => Fn z x) = fun z => {z : E.Carrier | TE.normalizedAbs z ≤ ρ}.indicator
          (fun z => ψ.complex (Algebra.trace F.Carrier E.Carrier (z * w) +
            x * Algebra.norm F.Carrier z)) z := by
        funext z
        by_cases hz : z ∈ D
        · simp only [Fn, Set.indicator_of_mem hz, Set.indicator_of_mem hx, Pi.one_apply,
            one_mul, AddChar.map_add_eq_mul]
          rw [Set.indicator_of_mem hz]
        · simp only [Fn, Set.indicator_of_notMem hz, zero_mul]
          rw [Set.indicator_of_notMem hz]
      rw [hpt, hgauss x hx0 w ρ (by rwa [habs]) (by rwa [habs]), hχ η hηk, habs,
        Set.indicator_of_mem hx, Pi.one_apply, one_mul, div_eq_mul_inv]
    · simp only [Fn, Set.indicator_of_notMem hx, mul_zero, zero_mul, integral_zero]
  -- inversion and negation
  set H : F.Carrier → ℂ := fun y =>
    B.indicator 1 y⁻¹ * ψ.complex (-(Algebra.norm F.Carrier w * y)) with hH
  have hinv : ∫ x, B.indicator 1 x * ψ.complex (-(Algebra.norm F.Carrier w * x⁻¹)) ∂μF.measure =
      ∫ x, H x⁻¹ ∂μF.measure := by
    simp only [H, inv_inv]
  have hpt2 : (fun y => ((TF.normalizedAbs y : ℂ)⁻¹) ^ 2 * H y) = fun y =>
      ((TF.normalizedAbs t : ℂ) ^ 2) *
        (B''.indicator 1 y * ψ.complex (-(Algebra.norm F.Carrier w * y))) := by
    funext y
    by_cases hy : y ∈ B''
    · have hy' : y⁻¹ ∈ B := (inv_mem_normBall_iff TF hk ht y).2 hy
      obtain ⟨-, habs, -⟩ := mem_normBall_unit TF hk (inv_ne_zero ht) hy
      rw [normalizedAbs_inv] at habs
      simp only [H, Set.indicator_of_mem hy', Set.indicator_of_mem hy, Pi.one_apply, one_mul, habs]
      push_cast
      field_simp
    · have hy' : y⁻¹ ∉ B := fun h => hy ((inv_mem_normBall_iff TF hk ht y).1 h)
      simp only [H, Set.indicator_of_notMem hy', Set.indicator_of_notMem hy, zero_mul, mul_zero]
  have hneg := integral_comp_mul_left TF μF (-1) (neg_ne_zero.2 one_ne_zero)
    (fun y => B''.indicator 1 y * ψ.complex (-(Algebra.norm F.Carrier w * y)))
  rw [normalizedAbs_neg, TF.normalizedAbs_one, Complex.ofReal_one, inv_one, one_mul] at hneg
  have hpt3 : (fun y => B''.indicator (1 : F.Carrier → ℂ) (-1 * y) *
      ψ.complex (-(Algebra.norm F.Carrier w * (-1 * y)))) =
      fun y => ψ.complex (y * Algebra.norm F.Carrier w) * B'.indicator 1 y := by
    funext y
    rw [neg_one_mul, mul_neg, neg_neg, mul_comm (Algebra.norm F.Carrier w) y, mul_comm]
    by_cases hy : y ∈ B'
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((neg_mem_normBall_iff TF _ _ _).2 hy)]
      simp only [Pi.one_apply]
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (fun h => hy ((neg_mem_normBall_iff TF _ _ _).1 h))]
  rw [hpt3] at hneg
  rw [hstep1, hswap]
  simp_rw [hinner]
  rw [integral_const_mul, hinv, integral_comp_inv TF μF H, hpt2, integral_const_mul, ← hneg]
  have htne : (TF.normalizedAbs t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
  have key : ∀ I : ℂ, c * LocalFactor.PadicAbelian.characterExtension TF η t *
      ((TF.normalizedAbs t : ℂ))⁻¹ * ((TF.normalizedAbs t : ℂ) ^ 2 * I) =
      c * LocalFactor.PadicAbelian.characterExtension TF η t * (TF.normalizedAbs t : ℂ) * I := by
    intro I
    field_simp
  rw [key]
  rfl

end Extension

end Langlands.Endoscopy.SU21.NormInduction
