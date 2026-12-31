import Langlands.Stabilization.Spectral.ProfileNorm
import Langlands.TraceFormula.TwistedDiscrete.FrequencyMass
import Langlands.Stabilization.Spectral.CharacterTranslateProof
import Langlands.TraceFormula.TwistedDiscrete.CanonicalProfileBound
import Langlands.Global.InfiniteAdelicTranslateApproximation
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof

/-! # Frequency decay for the normalized compression at one label -/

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

namespace Langlands.Stabilization.Spectral.Profile

open SelectedTrace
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

/-- Integrating the height derivative bound preserves every polynomial rate
of decay of the partial Fourier transform. -/
theorem frequency_decay (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (S : Slice B) {f : H → ℂ} (hf : IsAdelicTestFunction F G f) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, S.frequencyMass f p ≤ C * ((1 + ‖p‖) ^ r)⁻¹ := by
  let φ := B.splitTest f
  have hd (n : ℕ) : Integrable (fun q : H × A =>
      ‖iteratedFDeriv ℝ n (fun x => φ (q.1, x)) q.2‖) (S.measure.prod volume) := by
    have hi : Integrable (B.heightDerivative f n) m₀ :=
      (B.continuous_heightDerivative hsmooth hf.1 n).integrable_of_hasCompactSupport
      (B.heightDerivative_compact hf.2.1 n)
    exact (S.product.integrable_comp_of_integrable hi).congr
      (ae_of_all _ fun q => B.heightDerivative_mul_lift f n q.1 q.2)
  have hφ : Integrable (fun q => ‖φ q‖) (S.measure.prod volume) := by
    simpa only [norm_iteratedFDeriv_zero, Prod.mk.eta] using hd 0
  let g := fun y : H => heightBound r (fun x => φ (y, x))
  have hg : Integrable g S.measure :=
    (hφ.integral_prod_left.add ((integrable_finsetSum (Finset.range (r + 1))
      (fun n _ => (hd n).integral_prod_left)).const_mul ((2 : ℝ) ^ r))).const_mul _
  refine ⟨|∫ y, g y ∂S.measure|, abs_nonneg _, fun p => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [← integral_mul_const]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hg.mul_const _)
  have hrow := ae_all_iff.mpr (fun n => (hd n).prod_right_ae)
  filter_upwards [hrow] with y hy
  exact fourier_le_heightBound r (contDiff_const.mul (B.smooth_mul_lift hsmooth hf.1 y)) hy p


local notation "W₀" => Lp ℂ 2 (canonicalMeasure F G)
local notation "ρ₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG

omit [MeasurableSpace A] [BorelSpace A] in
private theorem shift_invariant (p : A) (w : H → ℂ) (x y : H)
    (hx : x ∈ normOneSubgroup F G) (hw : w (x * y) = w y) :
    shift B.ξ 1 (B.test w p) (x * y) = shift B.ξ 1 (B.test w p) y := by
  have he : B.height (x * y) = B.height y := by
    rw [Datum.height, Datum.height, characterLog_mul, (characterLog_eq_zero_iff F G x).mpr hx,
      zero_add]
  simp only [shift, map_mul, B.normOne x hx, one_mul, Datum.test_apply, he, hw]

omit [MeasurableSpace A] [BorelSpace A] in
private theorem translate_dimension (D : Submodule ℂ W₀) (K : Subgroup G∞)
    (hK : IsCompact (K : Set G∞)) (J : OpenSubgroup Af) (hJ : IsCompact (J : Set Af))
    (w : H → ℂ) (hwInf : ∀ t y, w (ofInfinite F G t * y) = w y)
    (hwJ : ∀ t ∈ J, ∀ y, w (ofFinite F G t * y) = w y)
    (a : G∞ → ℂ) (E : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ E]
    (ht : ∀ y, (fun k : K => a (k.val⁻¹ * y)) ∈ E)
    (e : ℕ) (M : ℝ)
    (hdim : ∀ (X : Submodule ℂ W₀), X ≤ D →
      (∀ x ∈ X, ∀ b ∈ J, ρ₀ (ofFinite F G b) x = x) →
      X ≤ hilbertCompactProfileSubspace (boundedAction ρ₀ (norm_canonicalL2RightAction hG)) K E →
      FiniteDimensional ℂ X ∧ (Module.finrank ℂ X : ℝ) ≤ M * (Module.finrank ℂ E : ℝ)^e)
    (p : A) :
    let X := translateSpace B.action D (B.test (fun y => a (infinite F G y) * w y) p)
    FiniteDimensional ℂ X ∧ (Module.finrank ℂ X : ℝ) ≤ M * (Module.finrank ℂ E : ℝ)^e := by
  let w' := shift B.ξ 1 (B.test w p)
  have he : shift B.ξ 1 (B.test (fun y => a (infinite F G y) * w y) p) =
      fun y => a (infinite F G y) * w' y := by
    funext y
    simp only [w', shift, Datum.test_apply]
    ring
  dsimp only [Datum.action]
  rw [translateSpace_characterTwist, he]
  refine hdim _ (fun _ hx => hx.1) ?_ ?_
  · intro x hx t ht'
    apply translateSpace_fixed hx
    intro y
    have hm : (ofFinite F G t)⁻¹ ∈ normOneSubgroup F G := by
      apply Subgroup.inv_mem
      exact compactSubgroup_le_normOneSubgroup F G (J.toSubgroup.map (ofFinite F G).toMonoidHom)
        (hJ.image (ofFinite F G).continuous) ⟨t, ht', rfl⟩
    have hw' : w' ((ofFinite F G t)⁻¹ * y) = w' y :=
      shift_invariant p w _ y hm (by rw [← map_inv, hwJ _ (J.inv_mem ht')])
    simp only [hw', map_mul, map_inv, infinite_ofFinite, inv_one, one_mul]
  · intro x hx
    rw [mem_hilbertCompactProfileSubspace]
    intro ℓ
    apply translateSpace_profile hx (fun k : K => ofInfinite F G k.val) E _ ℓ
    intro y
    have hw' (k : K) : w' ((ofInfinite F G k.val)⁻¹ * y) = w' y := by
      apply shift_invariant p w
      · apply Subgroup.inv_mem
        exact compactSubgroup_le_normOneSubgroup F G (K.map (ofInfinite F G).toMonoidHom)
          (hK.image (ofInfinite F G).continuous) ⟨_, k.property, rfl⟩
      · rw [← map_inv, hwInf]
    simpa only [hw', map_mul, map_inv, infinite_ofInfinite, Pi.smul_def, smul_eq_mul,
      mul_comm (w' y)] using E.smul_mem (w' y) (ht (infinite F G y))

omit [MeasurableSpace A] [BorelSpace A] in
/-- The approximating test is independent of frequency before normalization.
Both the rank bound and integral error are uniform. -/
theorem uniform_approximation (B : Datum hG A) (D : Submodule ℂ W₀)
    (K : Subgroup G∞) (hK : IsCompact (K : Set G∞))
    (L : ∀ p : Place, OpenSubgroup (Gₚ p)) (V : Finset Place)
    (f : G∞ → ℂ) (fs : ∀ p : Place, SchwartzBruhat (Gₚ p))
    (hc : Continuous f) (hi : Integrable (restrictedAdelicTest L V f fs) m₀)
    (hp : HasPolynomialProfileBound ρ₀ (norm_canonicalL2RightAction hG) D K)
    (ha : HasRapidProfileApproximation K f) :
    ∃ (b : ℕ → H → ℂ) (q : ℕ) (M C : ℝ), 0 ≤ M ∧ 0 ≤ C ∧ (∀ n, Integrable (b n) m₀) ∧
      (∀ n p, let X := translateSpace B.action D (B.test (b n) p)
              FiniteDimensional ℂ X ∧ (Module.finrank ℂ X : ℝ) ≤ M * ((n : ℝ) + 1)^q) ∧
      ∀ n, (∫ y, ‖restrictedAdelicTest L V f fs y - b n y‖ ∂m₀) ≤
        C / ((n : ℝ) + 1)^(2 * (q + 2)) := by
  classical
  by_cases hz : restrictedAdelicTest L V f fs =ᵐ[m₀] 0
  · have hzero (p : A) : translateSpace B.action D (B.test 0 p) = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      have h := hx.2 1 (fun _ => 1) (fun _ => 1) (by simp [Datum.test_apply])
      simpa using h
    refine ⟨fun _ => 0, 0, 0, 0, le_rfl, le_rfl, fun _ => integrable_zero _ _ _,
      fun n p => ?_, fun n => ?_⟩
    · dsimp only
      rw [hzero]
      exact ⟨inferInstance, by simp⟩
    · have h : (fun y => ‖restrictedAdelicTest L V f fs y - (0 : H → ℂ) y‖) =ᵐ[m₀] 0 := by
        filter_upwards [hz] with y hy using by simp [hy]
      rw [integral_congr_ae h]
      simp
  obtain ⟨J, w, hw, hwInf, hwJ, htest⟩ := exists_restricted_weight L V f fs hz
  obtain ⟨U, hU, huJ⟩ := (finiteAdelicGroupCompactOpenBasis F G).2.mem_iff.mp
    (J.isOpen.mem_nhds J.one_mem)
  have heq : restrictedAdelicTest L V f fs = fun x => f (infinite F G x) * w x :=
    funext (htest f)
  rw [heq] at hi hz ⊢
  have hn : ∃ t, f t ≠ 0 := by
    by_contra! hall
    exact hz (Eventually.of_forall fun x => by simp [hall])
  obtain ⟨e, M, hM, hdim⟩ := hp U
  obtain ⟨d, h⟩ := ha
  obtain ⟨P, C, S, a, E, hP, hC, hS, ha, hout, herr, hE, hsize, ht⟩ := h (2 * (d * e + 2))
  obtain ⟨u, hu, hu0, hwu⟩ := exists_integrable_majorant (infinite F G).toMonoidHom
    (ofInfinite F G) (infinite_ofInfinite F G) m₀ w hwInf f hc hn hi hS
  let b (n : ℕ) (x : H) := a n (infinite F G x) * w x
  have hweighted (n : ℕ) := weighted_error m₀ (infinite F G) (infinite F G).continuous.measurable
    w hw.measurable f (a n) hi (ha n) hu hu0 hwu (hout n) (by positivity) (herr n)
  refine ⟨b, d * e, M * P ^ e, C * ∫ x, u x ∂m₀, by positivity,
    mul_nonneg hC (integral_nonneg hu0), fun n => (hweighted n).1, ?_, ?_⟩
  · intro n p
    let := hE n
    have hX := translate_dimension (B := B) D K hK U hU w hwInf (fun t ht => hwJ t (huJ ht))
      (a n) (E n) (ht n) e M (hdim (E n) (hE n)) p
    refine ⟨hX.1, hX.2.trans ?_⟩
    rw [pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hsize n) e) hM
  · intro n
    exact (hweighted n).2.trans_eq (div_mul_eq_mul_div _ _ _)

end Langlands.Stabilization.Spectral.Profile
