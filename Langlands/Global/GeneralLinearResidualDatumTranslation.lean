import Langlands.Global.GeneralLinearResidualHigherPacketPairing
import Langlands.Automorphic.GeneralLinearCuspidalDatumAbsolutePacketBound
import Langlands.Automorphic.GeneralLinearCuspidalDatumBandFiniteness

/-! # Translation of compact profiles in a cuspidal datum pairing -/

noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearGroupPoints
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
open CuspidalPairPoles (IsTrivialOnSplitCentre)


variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "Q₁" => NormOneRationalQuotient F G
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
variable {φ : AdelicGL F (a + 1) → ℂ} {h : (Fin b → ℝ) → ℂ}

open scoped ENNReal Pointwise

/-- Pair a vector with packets built from the translates of a fixed profile. -/
def datumTranslatePairing (φ : AdelicGL F (a + 1) → ℂ) (y : H) (h : (Fin b → ℝ) → ℂ)
    (x : Fin b → ℝ) : ℂ :=
  datumProfilePairing F a d hd φ y (fun u => h (u - x))

theorem compactSupport_profile_sub (hs : HasCompactSupport h) (x : Fin b → ℝ) :
    HasCompactSupport (fun u => h (u - x)) := by
  simp only [sub_eq_add_neg]
  exact hs.comp_homeomorph (Homeomorph.addRight (-x))

private theorem exists_profile_cutoff {K : Set (Fin b → ℝ)} (hK : IsCompact K) :
    ∃ B : (Fin b → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) B ∧ HasCompactSupport B ∧
      ∀ u ∈ K, B u = 1 := by
  obtain ⟨L, hL, hKL, -⟩ := exists_compact_between hK isOpen_univ (Set.subset_univ K)
  obtain ⟨f, hf, -, hfL, hfK⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hK.isClosed hKL
  have hs : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    rw [hfL]
    exact hL.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hL.isClosed)
  exact ⟨fun u => (f u : ℂ), Complex.ofRealCLM.contDiff.comp hf,
    hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero,
    fun u hu => by simp only [(hfK u).mp hu, Complex.ofReal_one]⟩

private theorem l2_dist_le_of_enorm_le {X : Type} [MeasurableSpace X] {ν : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) {B : X → ℝ≥0∞}
    (hB : (∫⁻ q, B q ^ 2 ∂ν) < ∞) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ q, ‖f q - g q‖ₑ ≤ ENNReal.ofReal δ * B q) :
    dist (hf.toLp f) (hg.toLp g) ≤ δ * Real.sqrt (∫⁻ q, B q ^ 2 ∂ν).toReal := by
  have hsq : ‖hf.toLp f - hg.toLp g‖ₑ ^ 2 ≤
      ENNReal.ofReal δ ^ 2 * ∫⁻ q, B q ^ 2 ∂ν := by
    rw [← MemLp.toLp_sub, Lp.enorm_toLp,
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (hf.sub hg).aestronglyMeasurable,
      eLpNorm', ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun q => ?_
    simpa [mul_pow] using pow_le_pow_left₀ (bot_le) (h q) 2
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hB.ne) hsq
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ,
    toReal_enorm] using hr

set_option quotPrecheck false
local notation "Cosets" => Quotient (QuotientGroup.rightRel ((cuspidalDatumShape d hd).parabolic F))
local notation "pt" => fun (q : Q₁) (c : Cosets) => AdelicGL.rational F (a + 1) (Quotient.out c) *
  adelicHomeomorph F (a + 1) q.out.val
local notation "ht" => fun g => cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd g)

set_option quotPrecheck true
omit [CompactSpace (AdeleQuotient F)] in
theorem summable_datumPacketOnQuotient (φ : AdelicGL F (a + 1) → ℂ) (hs : HasCompactSupport h)
    (q : Q₁) : Summable (fun c : Cosets => h (ht (pt q c)) * φ (pt q c)) := by
  have hfin := finite_cosets_cuspidalDatumCentreProjection F d hd (Nat.succ_pos a)
    hs.isCompact (adelicHomeomorph F (a + 1) q.out.val)
    (by rw [ContinuousMulEquiv.symm_apply_apply]; exact q.out.property)
  refine summable_of_hasFiniteSupport (hfin.subset ?_)
  intro c hc
  by_contra hn
  exact hc (by simp only [image_eq_zero_of_notMem_tsupport hn, zero_mul])

omit [CompactSpace (AdeleQuotient F)] in
private theorem enorm_datumPacketOnQuotient_sub_le {k B : (Fin b → ℝ) → ℂ}
    (hs : HasCompactSupport h) (hts : HasCompactSupport k) {δ : ℝ}
    (hle : ∀ u, ‖h u - k u‖ₑ ≤ ENNReal.ofReal δ * ‖B u‖ₑ) (q : Q₁) :
    ‖datumPacketOnQuotient F a d hd φ h q - datumPacketOnQuotient F a d hd φ k q‖ₑ ≤
      ENNReal.ofReal δ * cuspidalDatumAbsolutePacket d hd φ B
        (adelicHomeomorph F (a + 1) q.out.val) := by
  have h₁ := summable_datumPacketOnQuotient F a d hd φ hs q
  have h₂ := summable_datumPacketOnQuotient F a d hd φ hts q
  unfold datumPacketOnQuotient cuspidalDatumPacket cuspidalDatumAbsolutePacket
  dsimp only
  rw [← h₁.tsum_sub h₂, ← ENNReal.tsum_mul_left]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun c => ?_)
  rw [← sub_mul, enorm_mul, ← mul_assoc]
  exact mul_le_mul_left (hle _) _

/-- The pairing with translated profiles is continuous in the full height variable. -/
theorem continuous_datumTranslatePairing {S : ∀ i, CuspidalOperatorRealization F (d i)}
    (hS : ∀ i, IsTrivialOnSplitCentre (S i)) (hφ : IsCuspidalDatumSection d hd S φ)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h) (y : H) :
    Continuous (datumTranslatePairing F a d hd φ y h) := by
  let T := fun (x u : Fin b → ℝ) => h (u - x)
  let P := fun x => datumPacketOnQuotient F a d hd φ (T x)
  have hP (x) : MemLp (P x) 2 dG := memLp_datumPacketOnQuotient F a d hd hS hφ
    (hh.comp (contDiff_id.sub (contDiff_const (c := x)))) (compactSupport_profile_sub hs x)
  let V := fun x => (hP x).toLp (P x)
  have heq : datumTranslatePairing F a d hd φ y h =
      fun x => ⟪canonicalNormOnePullback hGL y, V x⟫_ℂ := by
    funext x
    exact datumProfilePairing_eq_inner F a d hd (h := T x) (hP x).coeFn_toLp y
  rw [heq]
  refine continuous_const.inner ?_
  rw [Metric.continuous_iff]
  intro x ε hε
  let K := tsupport h + Metric.closedBall x 1
  obtain ⟨B, hb, hbs, hone⟩ := exists_profile_cutoff
    (K := K) (hs.isCompact.add (isCompact_closedBall x 1))
  let A := fun q : Q₁ => cuspidalDatumAbsolutePacket d hd φ B
    (adelicHomeomorph F (a + 1) q.out.val)
  have hA : (∫⁻ q, A q ^ 2 ∂dG) < ∞ :=
    lintegral_cuspidalDatumAbsolutePacket_sq_lt_top d hd (Nat.succ_pos a) hS hφ hb hbs
  let M := Real.sqrt (∫⁻ q, A q ^ 2 ∂dG).toReal
  let eps := ε / (M + 1)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have heps : 0 < eps := by unfold eps; positivity
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hh.continuous) eps heps
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro z hz
  obtain ⟨hzδ, hz₁⟩ := lt_min_iff.mp hz
  have hle (u) : ‖T z u - T x u‖ₑ ≤ ENNReal.ofReal eps * ‖B u‖ₑ := by
    by_cases hu : u ∈ K
    · rw [hone u hu, enorm_one, mul_one, ← ofReal_norm, ← dist_eq_norm]
      apply ENNReal.ofReal_le_ofReal
      apply le_of_lt (hdist _)
      rw [dist_eq_norm, show u - z - (u - x) = x - z by abel, ← dist_eq_norm, dist_comm]
      exact hzδ
    · have hzero (w) (hw : w ∈ Metric.closedBall x 1) : T w u = 0 := by
        change h (u - w) = 0
        apply image_eq_zero_of_notMem_tsupport
        exact fun hmem => hu ⟨u - w, hmem, w, hw, sub_add_cancel _ _⟩
      rw [hzero z (Metric.mem_closedBall.mpr hz₁.le), hzero x (Metric.mem_closedBall_self zero_le_one),
        sub_self, enorm_zero]
      exact bot_le
  refine lt_of_le_of_lt (l2_dist_le_of_enorm_le (hP z) (hP x) hA heps.le
    (enorm_datumPacketOnQuotient_sub_le F a d hd (compactSupport_profile_sub hs z)
      (compactSupport_profile_sub hs x) hle)) ?_
  calc
    eps * M < eps * (M + 1) := by nlinarith
    _ = ε := div_mul_cancel₀ _ (by positivity)

end Langlands.Global.GeneralLinearResidual
