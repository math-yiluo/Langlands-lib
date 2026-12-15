import Langlands.Covering.KazhdanPatterson.KPCentralCoordinates

/-! # A common neighborhood for power shift transfer -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration HarmonicAnalysis UnitConjugation Filter _root_.Topology

section Bounds
open Finset

variable {K A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  [NormedRing A] [NormedAlgebra K A] [IsUltrametricDist A] [FiniteDimensional K A]

-- The coefficient inequalities defining the neighborhood precede the choice
-- of a bound on the support of the input test.
private theorem uniform_factor [CompleteSpace K] {r : ℕ} (hr : r ≠ 0) :
    ∃ N ∈ 𝓝 (0 : A), ∀ R : ℝ, ∃ R' : ℝ, ∀ Y ∈ N,
      (∀ γ : Aˣ, ‖(1 + ((γ⁻¹ : Aˣ) : A) * Y * γ) ^ r - 1‖ ≤ R →
        ‖((γ⁻¹ : Aˣ) : A) * Y * γ‖ ≤ R') ∧
      ∀ w : A, Commute w ((1 + Y) ^ r - 1) → Commute w Y := by
  obtain ⟨π, hπpos, hπ1⟩ := NormedField.exists_norm_lt_one K
  have hπ0 : π ≠ 0 := norm_pos_iff.mp hπpos
  set μ : K := (r : K) * π with hμdef
  set d := Module.finrank K A
  set N : Set A := {Y | ∀ i : Fin d, ‖leftRegularCoefficients K (μ⁻¹ • Y) i‖ < 1 ∧
    ‖leftRegularCoefficients K ((μ ^ 2)⁻¹ • ((1 + Y) ^ r - 1)) i‖ < 1} with hNdef
  have h0 : leftRegularCoefficients K (0 : A) = 0 :=
    (leftRegularCoefficients_eq_zero_iff (F := K) (0 : A)).mpr IsNilpotent.zero
  have hN : ∀ᶠ Y in 𝓝 (0 : A), ∀ i : Fin d, ‖leftRegularCoefficients K (μ⁻¹ • Y) i‖ < 1 ∧
      ‖leftRegularCoefficients K ((μ ^ 2)⁻¹ • ((1 + Y) ^ r - 1)) i‖ < 1 := by
    refine Filter.eventually_all.mpr fun i => Filter.Eventually.and ?_ ?_
    · have hcont : Continuous fun Y : A => ‖leftRegularCoefficients K (μ⁻¹ • Y) i‖ :=
        ((continuous_apply i).comp (continuous_leftRegularCoefficients.comp
          (continuous_const.smul continuous_id))).norm
      refine Filter.Tendsto.eventually_lt_const ?_ (hcont.tendsto 0)
      simp [h0]
    · have hcont : Continuous fun Y : A =>
          ‖leftRegularCoefficients K ((μ ^ 2)⁻¹ • ((1 + Y) ^ r - 1)) i‖ :=
        ((continuous_apply i).comp (continuous_leftRegularCoefficients.comp
          (continuous_const.smul (((continuous_const.add continuous_id).pow r).sub
            continuous_const)))).norm
      refine Filter.Tendsto.eventually_lt_const ?_ (hcont.tendsto 0)
      simp [h0]
  refine ⟨N, hN, fun R => ?_⟩
  set c : ℝ := ‖(μ ^ 2)⁻¹‖ * max R 0 with hcdef
  have hc0 : 0 ≤ c := mul_nonneg (norm_nonneg _) (le_max_right _ _)
  set M : ℝ := ‖(1 : A)‖ + (1 + c) ^ d with hMdef
  have hM0 : 0 ≤ M := add_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _)
  have hroot : ∀ Y ∈ N, ∀ {M' : ℝ}, 0 ≤ M' →
      (∀ j < d, ‖((μ ^ 2)⁻¹ • ((1 + Y) ^ r - 1)) ^ j‖ ≤ M') →
      ‖Y‖ ≤ ‖μ‖ * M' ∧ ∀ w : A, Commute w ((1 + Y) ^ r - 1) → Commute w Y :=
    fun Y hY _ hM'0 hM' => powerShift_root_bound hr hπ0 hπ1 Y
      (fun i hi => (hY ⟨i, hi⟩).1.le) (fun i hi => (hY ⟨i, hi⟩).2.le) hM'0 hM'
  have hconj : ∀ Y ∈ N, ∀ γ : Aˣ, ((γ⁻¹ : Aˣ) : A) * Y * γ ∈ N := by
    intro Y hY γ i
    rw [smul_units_conj, leftRegularCoefficients_units_conj, units_conj_powerShift,
      smul_units_conj, leftRegularCoefficients_units_conj]
    exact hY i
  refine ⟨‖μ‖ * M, fun Y hY => ⟨fun γ hγ => ?_, fun w hw => ?_⟩⟩
  · refine (hroot _ (hconj Y hY γ) hM0 fun j hj => ?_).1
    set T : A := (μ ^ 2)⁻¹ • ((1 + ((γ⁻¹ : Aˣ) : A) * Y * γ) ^ r - 1)
    have hT : ‖T‖ ≤ 1 + c := by
      refine (norm_smul_le _ _).trans ?_
      have : ‖(μ ^ 2)⁻¹‖ * ‖(1 + ((γ⁻¹ : Aˣ) : A) * Y * γ) ^ r - 1‖ ≤ c :=
        mul_le_mul_of_nonneg_left (hγ.trans (le_max_left _ _)) (norm_nonneg _)
      linarith
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [pow_zero]
      exact le_add_of_nonneg_right (pow_nonneg (by linarith) _)
    · calc ‖T ^ j‖ ≤ ‖T‖ ^ j := norm_pow_le' T hj0
        _ ≤ (1 + c) ^ j := pow_le_pow_left₀ (norm_nonneg _) hT j
        _ ≤ (1 + c) ^ d := pow_le_pow_right₀ (by linarith) hj.le
        _ ≤ M := le_add_of_nonneg_left (norm_nonneg _)
  · set T : A := (μ ^ 2)⁻¹ • ((1 + Y) ^ r - 1)
    refine (hroot Y hY (M' := ∑ j ∈ range d, ‖T ^ j‖)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun j hj => ?_).2 w hw
    exact Finset.single_le_sum (f := fun j => ‖T ^ j‖) (fun _ _ => norm_nonneg _)
      (mem_range.mpr hj)

end Bounds

variable {F A B : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A]
  [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [Ring B] [Algebra F B] [FiniteDimensional F B] [TopologicalSpace B] [IsModuleTopology F B]
  [IsTopologicalRing B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]
variable [CharZero F]

omit [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem uniform_shift_test (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Algebra F A] [FiniteDimensional F A]
    [IsModuleTopology F A] {n : ℕ} (hn : n ≠ 0) :
    ∃ N ∈ 𝓝 (0 : A), ∀ g : SchwartzBruhat A, ∃ f : SchwartzBruhat A, ∀ X ∈ N,
      (∀ γ : Aˣ, f (↑γ⁻¹ * X * ↑γ) = g (↑γ⁻¹ * ((1 + X) ^ n - 1) * ↑γ)) ∧
      ∀ γ : Aˣ, γ ∈ conjugationCentralizer X ↔ γ ∈ conjugationCentralizer ((1 + X) ^ n - 1) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let b := Module.finBasis F A
  let : NormedRing A := leftRegularNormedRing b
  let : NormedAlgebra F A := leftRegularNormedAlgebra b
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : ProperSpace A := FiniteDimensional.proper F A
  let : IsUltrametricDist A := leftRegularNormedRing_ultrametric b
  obtain ⟨N, hN, h⟩ := uniform_factor (K := F) (A := A) hn
  refine ⟨N, hN, fun g => ?_⟩
  obtain ⟨R, hR⟩ := g.hasCompactSupport.isCompact.isBounded.exists_norm_le
  obtain ⟨R', hN'⟩ := h R
  let U := Metric.closedBall (0 : A) (max R' 1)
  have hu : IsCompact U := isCompact_closedBall _ _
  have ho : IsClopen U := IsUltrametricDist.isClopen_closedBall _
    (lt_of_lt_of_le one_pos (le_max_right R' 1)).ne'
  have hc : Continuous fun x : A => (1 + x) ^ n - 1 :=
    ((continuous_const.add continuous_id).pow n).sub continuous_const
  let φ : LocallyConstant A ℂ := ⟨fun x => g ((1 + x) ^ n - 1),
    (SchwartzBruhat.locallyConstant g).comp_continuous hc⟩
  let f : SchwartzBruhat A := ⟨LocallyConstant.indicator φ ho,
    (LocallyConstant.indicator φ ho).isLocallyConstant,
    HasCompactSupport.intro' hu ho.isClosed fun x hx =>
      LocallyConstant.indicator_of_notMem φ ho hx⟩
  refine ⟨f, fun X hx => ?_⟩
  constructor
  · intro γ
    rw [← units_conj_powerShift]
    by_cases hm : ↑γ⁻¹ * X * ↑γ ∈ U
    · exact LocallyConstant.indicator_of_mem φ ho hm
    · rw [show f _ = 0 from LocallyConstant.indicator_of_notMem φ ho hm]
      refine Eq.symm (not_ne_iff.mp fun he => hm ?_)
      unfold U
      rw [ mem_closedBall_zero_iff]
      exact ((hN' X hx).1 γ (hR _ (subset_tsupport _ he))).trans (le_max_left _ _)
  · intro γ
    rw [mem_conjugationCentralizer_iff, mem_conjugationCentralizer_iff]
    exact ⟨fun he => (((Commute.one_right _).add_right he).pow_right _).sub_right
      (Commute.one_right _), (hN' X hx).2 _⟩

variable [IsSemisimpleRing B]

private theorem uniform_shift_match (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Algebra F B] [FiniteDimensional F B]
    [IsModuleTopology F B] {n : ℕ} (hn : n ≠ 0) :
    ∃ T : SchwartzBruhat B → SchwartzBruhat B, ∀ᶠ X : B in 𝓝 0, ∀ g, X ∈ regularSet F B →
      (1 + X) ^ n - 1 ∈ regularSet F B ∧
      ∃ E : conjugationCentralizer X ≃ₜ* conjugationCentralizer ((1 + X) ^ n - 1),
        (∀ γ, (E γ).val = γ.val) ∧ ∀ μ : Measure Bˣ,
        KPOrbitalMatchAt F μ μ g (T g) X ((1 + X) ^ n - 1) E := by
  obtain ⟨N, hN, h⟩ := uniform_shift_test F hn (A := B)
  choose T hT using h
  let c : ℂ := kpPowerShiftScale F B n
  refine ⟨fun g => c • T g, ?_⟩
  filter_upwards [hN, kpPowerShiftDelta F n (Nat.cast_ne_zero.mpr hn)] with X hN' hδ g hX
  let f := T g
  have hx := hT g X hN'
  let Y := (1 + X) ^ n - 1
  let Θ := ContinuousMulEquiv.refl Bˣ
  have hH : ∀ γ, Θ γ ∈ conjugationCentralizer X ↔ γ ∈ conjugationCentralizer Y := hx.2
  let H := conjugationCentralizer Y
  let J := conjugationCentralizer X
  let E := subgroupEquiv Θ hH
  refine ⟨(hδ hX).1, E.symm, fun _ => rfl, fun μ => ?_⟩
  change KPOrbitalMatchAt F μ μ g (c • f) X Y E.symm
  intro _ _ μH _ _ ν hν hconv
  let : MeasurableSpace (LeftQuotient J) := borel _
  let : BorelSpace (LeftQuotient J) := ⟨rfl⟩
  let ν' := ν.map (cosetHomeomorph Θ hH)
  let μJ := μH.map E
  have : μJ.IsHaarMeasure := E.isHaarMeasure_map μH
  have : μJ.IsMulRightInvariant := isMulRightInvariant_map E μH
  have hpres : MeasurePreserving E.symm μJ μH := by
    have he : Measurable (E : H → J) := E.continuous.measurable
    have he' : Measurable (E.symm : J → H) := E.symm.continuous.measurable
    refine ⟨he', ?_⟩
    change (μH.map E).map E.symm = μH
    rw [Measure.map_map he' he, show (E.symm : J → H) ∘ E = id from funext E.symm_apply_apply,
      Measure.map_id]
  have hcompat : IsCompatible J μ μJ ν' := by
    have hm : μ.map Θ = μ := Measure.map_id
    rw [← hm]
    exact isCompatible_map_cosetHomeomorph Θ hH μ μH ν hν
  have : ν'.Regular := hcompat.regular
  let : T2Space F := LocalFieldTopology.t2Space F
  have hconv' : OrbitalIntegralConverges X ν' := regularOrbitalConvergence (F := F) X hX ν'
  refine ⟨borel _, ⟨rfl⟩, μJ, inferInstance, inferInstance, ν', hconv', hpres, hcompat, ?_⟩
  have heq : orbitalDistribution X ν' hconv' f = orbitalDistribution Y ν hconv g :=
    integral_orbitalIntegrand_map_cosetHomeomorph Θ hH g f (fun γ => (hx.1 γ).symm) ν
  rw [map_smul, heq, (hδ hX).2, mul_smul, smul_comm]
  rfl

/-- The descended Haar measure, transfer rule and neighborhood are fixed before
choosing the test. -/
theorem KPOrbitalDescent.uniformPowerShift {i : B →ₐ[F] A} (hi : KPOrbitalDescent i)
    {n : ℕ} (hn : n ≠ 0) (μA : Measure Aˣ) [μA.IsHaarMeasure] :
    ∃ (μB : Measure Bˣ) (_ : μB.IsHaarMeasure) (V : SchwartzBruhat A → SchwartzBruhat B),
    ∀ᶠ X : B in 𝓝 0, ∀ g, i ((1 + X) ^ n - 1) ∈ regularSet F A →
      X ∈ regularSet F B ∧ KPOrbitalMatchVia i μA μB g (V g) X (i ((1 + X) ^ n - 1)) := by
  obtain ⟨μB, hμB, T, hT⟩ := hi μA
  obtain ⟨U, hU⟩ := uniform_shift_match F hn (B := B)
  refine ⟨μB, hμB, U ∘ T, ?_⟩
  filter_upwards [hU, kpPowerDifference_det F n (Nat.cast_ne_zero.mpr hn)] with X hx hD g hA
  obtain ⟨hy, E, he, hE⟩ := hT _ hA
  have hX : X ∈ regularSet F B := by
    obtain ⟨had, hc⟩ := kpPowerDifference_ad F n X
    rw [mem_regularSet_iff] at hy ⊢
    rw [← (kpFittingDiscriminant _ _ hc hD.1).1, had, hy]
  obtain ⟨-, D, hd, hD'⟩ := hx (T g) hX
  exact ⟨hX, KPOrbitalMatchVia.trans (i := i) (j := AlgHom.id F B)
    (show KPOrbitalMatchVia i μA μB g (T g) ((1 + X) ^ n - 1) (i ((1 + X) ^ n - 1)) from ⟨E, he, by
      intro _ _ μH _ _ ν ha hconv
      obtain ⟨m, hm, μJ, hμJ, hμJ', νB, hB, hp, hc, h1⟩ := hE μH ν ha hconv
      exact ⟨m, hm, μJ, hμJ, hμJ', νB, hB, hp, hc, h1 g⟩⟩)
    ⟨D, hd, hD' μB⟩⟩

end Langlands.KazhdanPatterson
