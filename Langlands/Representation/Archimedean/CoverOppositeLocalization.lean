import Langlands.Representation.Archimedean.CoverOppositeModularIntegrability
import Langlands.Representation.Archimedean.NormalizedPowerLocalization

/-!
# Uniform localization of a compact section on the modular chart

The normalized weighted integral of a compact section with a split character
converges to its identity value, uniformly on compact sets of parameters.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Filter Set Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "L" => P.splitPart →L[ℝ] ℂ
local notation "ω" => P.coverOppositeCoordinateWeight p hp hP
local notation "n" => fun Y : W => R.coverExp p (Y : R.lieAlgebra)
local notation "c" => fun Y : W => P.coverCompactCoordinate p hp hP (n Y)
local notation "X" => fun Y : W => P.coverSplitCoordinate p hp hP (n Y)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (seed : C(R.coverMaximalCompact p, V))

/-- A compact section pulled back to opposite logarithmic coordinates and
multiplied by the exponential of a split parameter. -/
def coverOppositeTwistedSection (ℓ : L) (Y : W) : V :=
  P.coverOppositeParameterFactor p hp hP ℓ Y • seed (c Y)

local notation "F" => P.coverOppositeTwistedSection p hp hP seed

theorem continuous_coverOppositeTwistedSection :
    Continuous (fun z : W × L => F z.2 z.1) := by
  have hn : Continuous n := (R.continuous_coverExp p hp).comp continuous_subtype_val
  have hX : Continuous X :=
    (continuous_fst.comp (continuous_snd.comp (P.coverKANHomeomorph p hp hP).symm.continuous)).comp hn
  have hc : Continuous c := (P.continuous_coverCompactCoordinate p hp hP).comp hn
  exact (Complex.continuous_exp.comp (continuous_snd.clm_apply (hX.comp continuous_fst))).smul
    (seed.continuous.comp (hc.comp continuous_fst))

@[simp] theorem coverOppositeTwistedSection_zero (ℓ : L) : F ℓ 0 = seed 1 := by
  have hn : n (0 : W) = ((1 : K) : E) := R.coverExp_zero p hp
  simp only [coverOppositeTwistedSection, coverOppositeParameterFactor, hn,
    P.coverSplitCoordinate_compact, P.coverCompactCoordinate_compact, map_zero, Complex.exp_zero,
    one_smul]

variable [CompleteSpace V] [LocallyCompactSpace (P.coverContractingParabolic p)]
  [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  (μ : Measure (R.coverMaximalCompact p)) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]

local notation "Λ" => P.coverOppositeModularMeasure p hp hP μ

/-- Total mass of the determinant weight raised to a natural power in the
modular opposite chart. -/
def coverOppositePowerMass (N : ℕ) : ℝ := ∫ Y : W, ω Y ^ N ∂Λ

/-- Every polynomial moment of the twisted section is integrable after
sufficient localization. The normalized integral of the localized seed
then converges uniformly to its compact value at the identity. -/
theorem coverOppositeTwistedSection_localizes {Q : Set L} (hQ : IsCompact Q) (m : ℕ) :
    ∃ N : ℕ,
      (∀ j : ℕ, 0 < P.coverOppositePowerMass p hp hP μ (N + j)) ∧
      (∀ j : ℕ, ∀ ℓ ∈ Q, Integrable (fun Y : W =>
        (1 + ‖Y‖) ^ m * ‖ω Y ^ (N + j) • F ℓ Y‖) Λ) ∧
      (∀ j : ℕ, ∀ ℓ ∈ Q, Integrable (fun Y : W => ω Y ^ (N + j) • F ℓ Y) Λ) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ ℓ ∈ Q,
        ‖(P.coverOppositePowerMass p hp hP μ (N + j))⁻¹ •
          (∫ Y : W, ω Y ^ (N + j) • F ℓ Y ∂Λ) - seed 1‖ < ε := by
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  have hnorm : Continuous (fun ℓ : L => ‖ℓ‖) := @continuous_norm L _
  obtain ⟨B, hB⟩ := hQ.bddAbove_image hnorm.continuousOn
  obtain ⟨C, hC, r, hGrowth⟩ :=
    P.exists_norm_exp_coverSplitCoordinate_opposite_le p hp hP B
  let A := C * ‖seed‖
  have hA : 0 ≤ A := mul_nonneg (zero_le_one.trans hC) (norm_nonneg _)
  have hF (ℓ : L) (hℓQ : ℓ ∈ Q) (Y : W) : ‖F ℓ Y‖ ≤ A * (1 + ‖Y‖) ^ r := by
    have hℓ : ‖ℓ‖ ≤ B := hB ⟨ℓ, hℓQ, rfl⟩
    rw [coverOppositeTwistedSection, norm_smul]
    calc
      _ ≤ C * (1 + ‖Y‖) ^ r * ‖seed‖ :=
        mul_le_mul (hGrowth ℓ hℓ Y) (seed.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [A]; ring
  have hω := P.continuous_coverOppositeCoordinateWeight p hp hP
  have hrange := P.coverOppositeCoordinateWeight_mem_Icc p hp hP
  obtain ⟨N, hN⟩ :=
    P.exists_integrable_pow_mul_coverOppositeCoordinateWeight_pow_modular p hp hP μ (r + m)
  have hInt (k : ℕ) (hk : k ≤ r + m) :
      Integrable (fun Y : W => (1 + ‖Y‖) ^ k * ω Y ^ N) Λ := by
    refine hN.mono' ((((continuous_const.add continuous_norm).pow k).mul
      (hω.pow N)).measurable.aestronglyMeasurable) (Eventually.of_forall fun Y => ?_)
    have h₀ : 0 ≤ ω Y := (hrange Y).1
    have h₁ : 1 ≤ 1 + ‖Y‖ := le_add_of_nonneg_right (norm_nonneg Y)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ hk) (pow_nonneg h₀ _)
  let envelope (Y : W) := (A + ‖seed 1‖) * (1 + ‖Y‖) ^ r
  have henv (Y : W) : 0 ≤ envelope Y := by dsimp [envelope]; positivity
  have hbound (ℓ : L) (hℓQ : ℓ ∈ Q) (Y : W) : ‖F ℓ Y - seed 1‖ ≤ envelope Y := by
    have h₁ : 1 ≤ (1 + ‖Y‖) ^ r := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg Y))
    calc
      _ ≤ ‖F ℓ Y‖ + ‖seed 1‖ := norm_sub_le _ _
      _ ≤ A * (1 + ‖Y‖) ^ r + ‖seed 1‖ * (1 + ‖Y‖) ^ r :=
        add_le_add (hF ℓ hℓQ Y) (le_mul_of_one_le_right (norm_nonneg _) h₁)
      _ = _ := (add_mul _ _ _).symm
  have hbase : Integrable (fun Y : W => ω Y ^ N) Λ := by simpa using hInt 0 (Nat.zero_le _)
  have henvInt : Integrable (fun Y : W => ω Y ^ N * envelope Y) Λ := by
    convert (hInt r (Nat.le_add_right r m)).const_mul (A + ‖seed 1‖) using 1
    ext Y
    dsimp [envelope]
    ring
  have hJoint := P.continuous_coverOppositeTwistedSection p hp hP seed
  have hSection (ℓ : L) : Continuous (F ℓ) :=
    hJoint.comp (continuous_id.prodMk continuous_const)
  have hLocal (ε : ℝ) (hε : 0 < ε) : ∃ U : Set W, IsOpen U ∧ 0 ∈ U ∧
      ∀ Y ∈ U, ∀ ℓ ∈ Q, ‖F ℓ Y - seed 1‖ ≤ ε := by
    have hOpen : IsOpen {z : W × L | ‖F z.2 z.1 - seed 1‖ < ε} :=
      isOpen_lt (hJoint.sub continuous_const).norm continuous_const
    have hNear : ∀ᶠ Y in 𝓝 (0 : W), ∀ ℓ ∈ Q, ‖F ℓ Y - seed 1‖ < ε :=
      hQ.eventually_forall_of_forall_eventually fun ℓ _ => hOpen.mem_nhds (by simpa using hε)
    obtain ⟨U, hUle, hU, hzero⟩ := mem_nhds_iff.mp hNear
    exact ⟨U, hU, hzero, fun Y hY ℓ hℓ => (hUle hY ℓ hℓ).le⟩
  have hLoc := normalizedPowerLocalization Λ ω 0 (fun ℓ : Q => F ℓ) (seed 1) envelope N
    hω hrange (P.coverOppositeCoordinateWeight_zero p hp hP)
    (fun Y => (P.coverOppositeCoordinateWeight_eq_one_iff p hp hP Y).mp)
    (P.isCompact_coverOppositeCoordinateWeight_superlevel p hp hP)
    (fun ℓ => (hSection ℓ).stronglyMeasurable.aestronglyMeasurable) henv
    (fun ℓ => hbound ℓ ℓ.property) (fun ε hε => by
      obtain ⟨U, hU, hzero, hUF⟩ := hLocal ε hε
      exact ⟨U, hU, hzero, fun Y hY ℓ => hUF Y hY ℓ ℓ.property⟩)
    hbase henvInt
  refine ⟨N, hLoc.1, ?_, fun j ℓ hℓ => hLoc.2.1 j ⟨ℓ, hℓ⟩, fun ε hε => ?_⟩
  · intro j ℓ hℓ
    refine (hN.const_mul A).mono' ((((continuous_const.add continuous_norm).pow m).mul
      (((hω.pow _).smul (hSection ℓ)).norm)).measurable.aestronglyMeasurable)
      (Eventually.of_forall fun Y => ?_)
    have h₀ : 0 ≤ ω Y := (hrange Y).1
    have hpow : ω Y ^ (N + j) ≤ ω Y ^ N := by
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg h₀ _) (pow_le_one₀ h₀ (hrange Y).2)
    rw [Real.norm_of_nonneg (by positivity), norm_smul,
      Real.norm_of_nonneg (pow_nonneg h₀ _)]
    calc
      _ ≤ (1 + ‖Y‖) ^ m * (ω Y ^ N * (A * (1 + ‖Y‖) ^ r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpow (hF ℓ hℓ Y) (norm_nonneg _)
          (pow_nonneg h₀ _)) (by positivity)
      _ = _ := by rw [pow_add]; ring
  · exact (hLoc.2.2 ε hε).mono fun j hj ℓ hℓ => hj ⟨ℓ, hℓ⟩

end Langlands.RealReductive.ParabolicPair
