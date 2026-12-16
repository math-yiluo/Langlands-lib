import Langlands.Global.GeneralLinearResidualDatumResidueLimits

/-! # Removing the profile from the transverse residues -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory NumberField Set
open scoped Topology ComplexConjugate
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
variable {b m : ℕ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "V" => EuclideanSpace ℝ (Fin m)

/-- Height vectors on which the pulled back exponential has positive real part. -/
def positivePhaseSet (Φ : V →ₗ[ℝ] Y) (z : Fin m → ℂ) : Set Y :=
  {y | ∀ x : V, Φ x = y → 0 < (Complex.exp (-∑ j, z j * (x j : ℂ))).re}

theorem positivePhaseSet_mem {Φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin b → ℝ)}
    (hi : Function.Injective Φ) (z : Fin m → ℂ) : positivePhaseSet Φ z ∈ 𝓝 0 := by
  obtain ⟨L, hL⟩ := Φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let p := fun y : Y => (Complex.exp (-∑ j, z j * (L y j : ℂ))).re
  have hp : Continuous p := by
    have hc := L.continuous_of_finiteDimensional
    unfold p
    fun_prop
  have hpos : 0 < p 0 := by simp [p]
  filter_upwards [hp.continuousAt.eventually (lt_mem_nhds hpos)] with y hy x hx
  subst y
  simpa only [p, show L (Φ x) = x from DFunLike.congr_fun hL x] using hy

theorem compactHeightLaplace_ne_zero_of_support {Φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin b → ℝ)}
    (hi : Function.Injective Φ) (z : Fin m → ℂ) {f : (Fin b → ℝ) → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) (h0 : f 0 = 1)
    (hp : tsupport f ⊆ positivePhaseSet Φ z) :
    compactHeightLaplace (cuspidalDatumMellinProfile Φ (fun y => (f y : ℂ))) z ≠ 0 := by
  let g := fun x : V => Complex.exp (-∑ j, z j * (x j : ℂ)) * (f (Φ x) : ℂ)
  have hg : Continuous g := by
    have hc := Φ.continuous_of_finiteDimensional
    unfold g
    fun_prop
  have hgs : HasCompactSupport g := by
    have hs' := hs.comp_isClosedEmbedding
      (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi))
    exact (hs'.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left
  have hgn (x : V) : 0 ≤ (g x).re := by
    by_cases he : f (Φ x) = 0
    · simp [g, he]
    have h := hp (subset_tsupport f he) x rfl
    simpa only [g, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      using mul_nonneg h.le (hn (Φ x))
  have hpos : 0 < (∫ x, g x).re := by
    rw [← RCLike.re_eq_complex_re, ← integral_re (hg.integrable_of_hasCompactSupport hgs)]
    exact (Complex.continuous_re.comp hg).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hgs.comp_left (g := Complex.re) rfl) hgn (x := 0) (by simp [g, h0])
  change (∫ x, g x) ≠ 0
  exact fun he => by simp [he] at hpos

variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)

/-- One real bump makes both Laplace factors nonzero at a prescribed point. -/
theorem exists_laplaceWeight_ne_zero (i : Fin C.l) (s : Z) :
    ∃ f : Y → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ C.laplaceWeight f i s ≠ 0 := by
  have h₁ := positivePhaseSet_mem C.hi (blockHeightParameter C.sourceMatrix s)
  have h₂ := positivePhaseSet_mem C.hj (blockHeightParameter (C.targetMatrix i) s)
  obtain ⟨f, hp, hs, hf, hn, h0⟩ := exists_contDiff_tsupport_subset (n := ⊤) (inter_mem h₁ h₂)
  have hnn : ∀ y, 0 ≤ f y := fun y => (hn (mem_range_self y)).1
  refine ⟨fun y => (f y : ℂ), Complex.ofRealCLM.contDiff.comp hf,
    hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero, ?_⟩
  unfold laplaceWeight
  refine mul_ne_zero (compactHeightLaplace_ne_zero_of_support C.hi _ hf.continuous hs hnn h0
    (hp.trans inter_subset_left)) ?_
  simp only [cuspidalDatumMellinProfile, Complex.conj_ofReal]
  exact compactHeightLaplace_ne_zero_of_support C.hj (blockHeightParameter (C.targetMatrix i) s)
      hf.continuous hs hnn h0 (hp.trans inter_subset_right)

variable (hc : C.HasCorootChart) (D : HeightIntervalChart b) (j h : Fin D.k)
    (g : Fin C.l → (Fin b → ℂ) → ℂ)

/-- The translated limit hypothesis for every smooth compactly supported profile. -/
def HasProfileGapLimits (s : Z) : Prop :=
  ∀ f : Y → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    C.HasTranslatedGapLimits hc D j h f g s

variable {C hc D j h g} {s : Fin b → ℂ} {f : (Fin b → ℝ) → ℂ}

private theorem tendsto_residueLine (D : HeightIntervalChart b) (s : Z) :
    Tendsto (fun w : ℂ => s + w • D.blockDirection) (𝓝[≠] 0) (𝓝 s) := by
  have h : Continuous (fun w : ℂ => s + w • D.blockDirection) := by fun_prop
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))

/-- A profile chosen at the limiting parameter allows division even when the
eventual application involves a different profile vanishing at that point. -/
theorem HasProfileGapLimits.tendsto_coefficient (H : C.HasProfileGapLimits hc D j h g s)
    (hs : Function.Injective s) (i : Fin C.l) :
    Tendsto (fun w : ℂ => D.singletonGap j h (s + w • D.blockDirection) *
      g i (s + w • D.blockDirection)) (𝓝[≠] 0) (𝓝 (D.transverseResidue j h (g i) s)) := by
  obtain ⟨f, hf, hcp, hne⟩ := C.exists_laplaceWeight_ne_zero i s
  have hw := ((C.differentiable_laplaceWeight hf hcp i).continuous.tendsto s).comp (tendsto_residueLine D s)
  have ht : Tendsto (fun w : ℂ => D.singletonGap j h (s + w • D.blockDirection) *
      g i (s + w • D.blockDirection)) (𝓝[≠] 0)
        (𝓝 (C.weightedResidue D j h f g i s / C.laplaceWeight f i s)) := by
    apply (((H f hf hcp).tendsto_weightedResidue hs i).div hw hne).congr'
    filter_upwards [hw.eventually (eventually_ne_nhds hne)] with w hw'
    apply (div_eq_iff hw').mpr
    simp only [Function.comp_apply]
    ring
  unfold HeightIntervalChart.transverseResidue
  rwa [ht.limUnder_eq]

theorem HasProfileGapLimits.weightedResidue_eq (H : C.HasProfileGapLimits hc D j h g s)
    (hs : Function.Injective s) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcp : HasCompactSupport f)
    (i : Fin C.l) :
    C.weightedResidue D j h f g i s = C.laplaceWeight f i s * D.transverseResidue j h (g i) s := by
  have hw := ((C.differentiable_laplaceWeight hf hcp i).continuous.tendsto s).comp (tendsto_residueLine D s)
  refine tendsto_nhds_unique ((H f hf hcp).tendsto_weightedResidue hs i) ?_
  apply (hw.mul (H.tendsto_coefficient hs i)).congr'
  exact Eventually.of_forall fun w => mul_left_comm _ _ _

/-- On the shorter plane the same profile and translation factors act on the
new coefficients, given by the transverse residues without any weights. -/
theorem groupedEntry_residue_blockSum (B : HeightIntervalChart b) (x' : B.Centre)
    (H : ∀ᵐ v, C.HasProfileGapLimits hc D j h g (B.planeParameter x' v))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcp : HasCompactSupport f) :
    B.groupedEntry x' (fun y z => D.transverseResidue j h (C.blockSum hc f g y z)) =
      B.groupedEntry x' (C.blockSum hc f (fun i => D.transverseResidue j h (g i))) := by
  rw [groupedEntry_transverseResidue_eq B x' (H.mono fun _ hv => hv f hf hcp)]
  funext y z
  unfold HeightIntervalChart.groupedEntry groupedPlanePairing
  congr 1
  apply integral_congr_ae
  filter_upwards [H, B.ae_injective_planeParameter x'] with v hv hs
  exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (hv.weightedResidue_eq hs hf hcp i)

end Langlands.Global.GeneralLinearResidual.DatumGramContour
