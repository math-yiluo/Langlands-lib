import Langlands.Stabilization.Spectral.SelectedMain
import Langlands.Stabilization.Spectral.ProfileFrequency
import Langlands.Stabilization.Spectral.RestrictedSliceProof
import Langlands.TraceFormula.TwistedDiscrete.SelectionTranslateEstimateProof

/-! # Trace norm decay and integrability for the selected main operator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Manifold ContDiff RealInnerProductSpace FourierTransform
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.SelectedFourier
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Stabilization.Spectral

namespace Profile

open SelectedTrace Langlands.RealReductive
universe u
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hsmooth : SmoothOfRelativeDimension d G.X.hom} {hG : IsConnectedReductive G}
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {B : Datum hG A}

local notation "H" => AdelicGroupPoints F G
local notation "m₀" => (Measure.haar : Measure H)
local notation "Place" => Langlands.Global.FinitePlace F
local notation "Gₚ" => fun p : Place => PlaceGroupPoints F G (Sum.inr p)
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G


omit [MeasurableSpace A] [BorelSpace A] in
private theorem main_profile_bound (s : Label F G hsmooth)
    (L : ∀ p : Place, OpenSubgroup (Gₚ p)) (V : Finset Place)
    (B : Datum hG A)
    (hc : IsCompact (CanonicalSelectedTrace.outside (G := G) L V : Set H))
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (R : RealReductiveGroup 𝔸 G∞) :
    HasPolynomialProfileBound (canonicalL2RightAction F G centralSplitTorusCharacter hG)
      (norm_canonicalL2RightAction hG) (mainSpace s L V B) R.maximalCompact := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
  let _ : LieGroup I (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  let incl := (ofInfinite F G).toMonoidHom
  let K := CanonicalSelectedTrace.outside (G := G) L V
  have hK : ∀ x ∈ K, B.ξ x = 1 :=
    fun x hx => B.normOne x (compactSubgroup_le_normOneSubgroup F G K hc hx)
  have hsm : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (B.ξ (incl x) : ℂ)) :=
    smooth_infinite_character B.ξ hsmooth B.continuous_ξ
  let ℓ := twistDifferential I B.ξ incl
  have hℓ := twistDifferential_lie I (χ := B.ξ) («ι» := incl) hsm
  let ν := s.ν.comp (centerShift (-ℓ) (neg_lie_eq_zero hℓ))
  let c := fun g => (B.ξ g : ℂ)⁻¹ * s.c g
  have hν : ν.comp (centerShift ℓ hℓ) = s.ν := by
    apply AlgHom.ext
    intro z
    change s.ν (centerShift (-ℓ) _ (centerShift ℓ _ z)) = s.ν z
    apply congrArg s.ν
    simpa only [neg_neg] using centerShift_neg (-ℓ) (neg_lie_eq_zero hℓ) z
  have hcc : (fun g => (B.ξ g : ℂ) * c g) = s.c := by
    funext g
    exact mul_inv_cancel_left₀ (Circle.coe_ne_zero _) _
  have hspace := selectedSubspace_characterTwist_of_contMDiff I
    (norm_canonicalL2RightAction hG) (χ := B.ξ) («ι» := incl) hsm ν (awayPoints F G V) c hK
  rw [hν, hcc] at hspace
  have hW : mainSpace s L V B = canonicalSelectedSubspace F G hG hsmooth ν K (awayPoints F G V) c :=
    hspace
  rw [hW]
  exact canonical_profile_bound hG hsmooth ν K (awayPoints F G V) c R

omit [MeasurableSpace A] [BorelSpace A] in
private theorem main_approximation (s : Label F G hsmooth)
    (L : ∀ p : Place, OpenSubgroup (Gₚ p)) (V : Finset Place)
    (B : Datum hG A) (hc : IsCompact
    (CanonicalSelectedTrace.outside (G := G) L V : Set H))
    {f : H → ℂ} (hf : Integrable f m₀) (ht : IsRestrictedTensor hsmooth L V f) :
    ∃ (q : ℕ) (M C : ℝ), 0 ≤ M ∧ 0 ≤ C ∧ ∀ p,
    ∃ T : ℕ → mainSpace s L V B →L[ℂ] mainSpace s L V B,
      (∀ n, FiniteDimensional ℂ (T n).toLinearMap.range) ∧
      (∀ n, (Module.finrank ℂ (T n).toLinearMap.range : ℝ) ≤ M * ((n : ℝ) + 1)^q) ∧
      ∀ n, ‖mainOp s L V B hf p - T n‖ ≤ C / ((n : ℝ) + 1)^(2 * (q + 2)) := by
  obtain ⟨finf, fs, hsm, hk, rfl⟩ := ht
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  obtain ⟨_,⟨R⟩⟩ := MatrixRealization.infinite_realReductiveGroup F G hG
  have hp := main_profile_bound s L V B hc R
  obtain ⟨b, q, M, C, hM, hC, hb, hX, he⟩ := uniform_approximation B (mainSpace s L V B)
    R.maximalCompact R.isCompact_maximalCompact L V finf fs hsm.continuous hf hp
    (InfiniteAdelicGroupPoints.exists_translateApproximation F G hG hsmooth R.maximalCompact
      R.isCompact_maximalCompact finf hsm hk)
  let c := ‖(centralDeterminant B.θa : ℂ)⁻¹‖
  have hc0 : 0 ≤ c := norm_nonneg _
  refine ⟨q, M, c * C, hM, mul_nonneg hc0 hC, fun p => ?_⟩
  let T := fun n => mainOp s L V B (hb n) p
  have hr (n : ℕ) := compressed_rank B.action B.norm_action m₀ B.orbit (mainSpace s L V B)
    (SelectedTrace.invariant (s.parts L V B.action B.norm_action)) B.U (B.test (b n) p)
    (B.integrable_test (hb n) p) (hX n p).1
  refine ⟨T, fun n => (hr n).1, fun n => (Nat.cast_le.mpr (hr n).2).trans (hX n p).2, fun n => ?_⟩
  refine (compressed_error B.action B.norm_action m₀ B.orbit (mainSpace s L V B) B.U _ _
    (B.integrable_test hf p) (B.integrable_test (hb n) p)).trans ?_
  simp only [Datum.test_apply, ← mul_sub, norm_mul, Circle.norm_coe, mul_one, integral_const_mul]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (he n) hc0


private theorem rapid (s : Label F G hsmooth)
    (L : ∀ p : Place, OpenSubgroup (Gₚ p)) (V : Finset Place)
    (S : Slice B) (hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
    (hc : IsCompact (CanonicalSelectedTrace.outside (G := G) L V : Set H))
    {f : H → ℂ} (hf : Integrable f m₀) (ht : IsRestrictedTensor hsmooth L V f)
    (hk : IsAdelicTestFunction F G f) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, IsTraceClass (mainOp s L V B hf p) ∧
      ∀ (I : Set (mainSpace s L V B)) (b : HilbertBasis I ℂ (mainSpace s L V B)),
        traceNormIn b (mainOp s L V B hf p) ≤ C * ((1 + ‖p‖) ^ r)⁻¹ := by
  obtain ⟨q, M, C₁, hM, hC₁, happ⟩ := main_approximation s L V B hc hf ht
  obtain ⟨C₂, hC₂, hmass⟩ := frequency_decay hsmooth S hk (r * 2)
  let C := max C₁ C₂
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  let D := M * (2 * C) + (M * (2 ^ q + 1) * (2 * C)) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2
  refine ⟨|D|, abs_nonneg _, fun p => ?_⟩
  let w := ((1 + ‖p‖) ^ r)⁻¹
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : w ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))
  have hop : ‖mainOp s L V B hf p‖ ≤ C * w ^ 2 := by
    have hle : ‖mainOp s L V B hf p‖ ≤ S.frequencyMass f p := by
      apply ContinuousLinearMap.opNorm_le_bound _ (S.frequencyMass_nonneg f p)
      exact S.compressedTest_le_frequencyMass hf B.norm_action B.orbit (B.action_lift hθ)
        (fun _ : Unit => mainSpace s L V B) B.U () p
    refine (hle.trans (hmass p)).trans ?_
    rw [pow_mul, ← inv_pow]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  obtain ⟨T, ht, hrank, he⟩ := happ p
  have he' (n : ℕ) : ‖mainOp s L V B hf p - T n‖ ≤ C / ((n : ℝ) + 1)^(2 * (q + 2)) :=
    (he n).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have h (I : Set (mainSpace s L V B)) (b : HilbertBasis I ℂ (mainSpace s L V B)) :=
    norm_decay b (mainOp s L V B hf p) T q M C w hM hC hw hw' hop ht hrank he'
  obtain ⟨I, b, _⟩ := exists_hilbertBasis ℂ (mainSpace s L V B)
  exact ⟨(h I b).1, fun J a => (h J a).2.trans (mul_le_mul_of_nonneg_right (le_abs_self D) hw)⟩

end Profile

universe u

/-- Rapid trace norm decay at each label, with finite families handled by
integrating a sufficiently high power and summing over the labels. -/
theorem selectedMain : SelectedMainStatement.{u} := by
  intro F _ _ G _ _ d hsmooth hG A _ _ _ _ _ B S hθ L hL V f ht hf
  have hreg (s : Label F G hsmooth) : IsCompact
      (CanonicalSelectedTrace.outside (G := G) L V : Set (AdelicGroupPoints F G)) ∧
      IsAdelicTestFunction F G f ∧ S.FourierRegular f := by
    obtain ⟨a, b, ha, hb, e⟩ := ht
    rw [e]
    have h := restrictedSlice characterTranslate levelSelectedTranslateEstimate S s L hL V a b ha hb
    exact ⟨h.1, h.2.1, h.2.2.2.1⟩
  have hr := fun s => Profile.rapid s L V S hθ (hreg s).1 hf ht (hreg s).2.1
  refine ⟨hr, ?_⟩
  intro labels hfin
  let r := Module.finrank ℝ A + 1
  have hi : Integrable (fun p : A => ((1 + ‖p‖) ^ r)⁻¹) := by
    have hdim : (Module.finrank ℝ A : ℝ) < r := by exact_mod_cast Nat.lt_succ_self _
    refine (integrable_one_add_norm hdim).congr (ae_of_all _ fun p => ?_)
    simp only [Real.rpow_neg (show 0 ≤ 1 + ‖p‖ by positivity), Real.rpow_natCast]
  choose C _ h using fun j : labels => hr j.val r
  refine ⟨?_, fun j p => (h j p).1, fun j p => C j * ((1 + ‖p‖) ^ r)⁻¹,
    fun j => hi.const_mul _, Summable.of_finite, fun j => ae_of_all _ fun p => (h j p).2⟩
  intro j
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let : IsFiniteMeasure (canonicalMeasure F G) := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  let : SecondCountableTopology (CanonicalQuotient F G) :=
    TopologicalSpace.Quotient.secondCountableTopology
      (LeftCosetSpace.isOpenQuotientMap_mk (canonicalRationalSubgroup F G)).isOpenMap
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : TopologicalSpace.SeparableSpace (Lp ℂ 2 (canonicalMeasure F G)) := by infer_instance
  obtain ⟨I, b, _⟩ := exists_hilbertBasis ℂ (mainSpace j.val L V B)
  have : Countable I := countable_of_hilbertBasis b
  have he (p : A) := (operatorTraceBasis _ _ _ b (h j p).1).2
  simp_rw [he, traceIn]
  exact AEStronglyMeasurable.tsum fun i => (S.integrable_diagonal hf B.norm_action B.orbit
    (B.action_lift hθ) (fun t : labels => mainSpace t.val L V B) B.U (hreg j.val).2.2 j
    (b i)).aestronglyMeasurable

end Langlands.Stabilization.Spectral
