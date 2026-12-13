import Langlands.Covering.KazhdanPatterson.KPRealAngleContinuationPair
import Langlands.Covering.KazhdanPatterson.KPArchimedeanSliceCompactFinite
import Langlands.Covering.KazhdanPatterson.KPWeilRealQuadraticSliceInverse

/-! # Rotation amplitudes for genuine compact-finite real sections -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open NumberField Set MeasureTheory Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear.PositiveSpherical
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.Archimedean.RealBlockRotation Langlands.Global.HeckeFunctionalEquation
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open scoped Classical

namespace Langlands.KazhdanPatterson

universe u w

attribute [local instance] trivialCoefficientAction

section General
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type w} [CommGroup A]

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  {i j : Fin (m + 1)} {v : NumberField.InfinitePlace K} (hv : v.IsReal) (χ : HeckeCharacter K)
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "V" => (Fin (m + 1) → ℂ)
local notation "r" => (m + 1)
local notation "P" => ArchimedeanPlaceModel.ofIsReal hv
local notation "dᵥ" => realCompletionCharacterData hv (χ.infiniteComponent v)

open KTheory
open NormalizedTwoCocycle.Extension (inl)
open scoped Real

/-- The two rotation models follow from compact finiteness and the central
sign for a full turn in degree two. -/
theorem kpRealQuarterTurnAmplitude (hζ : (primitiveRoots n K).Nonempty) (hp : IsCoveringMap p)
    (hA : ∀ a : A, a ^ n = 1) (hij : j.val = i.val + 1)
    (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ)
    (ε : A →* ℂˣ) (k : ℝ → E) (hk : Continuous k) (hk₀ : k 0 = 1)
    (hkadd : ∀ s t, k (s + t) = k s * k t)
    (hkproj : ∀ t, p (k t) = (P).inclusion r (blockRotation r i t))
    (hfull : n = 2 → ∃ z, k (2 * π) = inl D.cocycle z ∧ (ε z : ℂ) = -1)
    (f : E → ℂ) (hfc : Continuous f) (hfs : IsArchimedeanSmooth p f)
    (hfin : IsInfiniteCompactFinite p f) (hgen : IsGenuine (inl D.cocycle) ε f)
    (hind : IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c) ω f)
    (g : E) (hg : (P).component (p g) ∈ unitaryCompact ℝ r) :
    KPRealAngleAmplitude n (dᵥ).parity.val (fun t => f (k t * g)) := by
  rcases eq_one_or_eq_two_of_isReal hζ hv with hn | hn
  · subst n
    refine Or.inl ⟨rfl, (dᵥ).parity.isLt, ?_, fun t =>
      kpRealLinearSliceParity D c hv hA hij hχ U hind hkadd (hkproj π) t g⟩
    let proj := kpNumberFieldAdelicProjection D
    have hinj : Function.Injective proj := by
      intro u v huv
      simpa only [pow_one] using pow_eq_of_map_eq_of_central_kernel 1 proj
        (kpNumberFieldAdelicProjection_ker_le_center D)
        (kpNumberFieldAdelicProjection_ker_pow D hA) huv
    let e := MulEquiv.ofBijective proj ⟨hinj, kpNumberFieldAdelicProjection_surjective D⟩
    let s := e.symm.toMonoidHom.comp ((P).inclusion r)
    have hs : Continuous s := by
      have he : Continuous e.symm := e.toEquiv.continuous_symm_iff.mpr hp.isLocalHomeomorph.isOpenMap
      have hP : Continuous ((P).inclusion r) :=
        continuous_subtype_val.comp (P).inclusionHomeomorph.continuous
      exact he.comp hP
    have hproj (b : GeneralLinear r ℝ) : proj (s b) = (P).inclusion r b := e.apply_symm_apply _
    have heq : k = fun t => s (blockRotation r i t) :=
      funext fun t => hinj ((hkproj t).trans (hproj _).symm)
    rw [heq]
    exact exists_trigPoly_kpArchimedeanSlice_of_isReal hv proj s hs hproj hg hfc hfin (by omega)
  · obtain ⟨z, hturn, hsign⟩ := hfull hn
    have hanti := isGenuine_coveredRealRotation_antiperiodic hkadd hturn hsign hgen g
    have hdiff : ContDiff ℝ 1 (fun t => f (k t * g)) :=
      (contDiff_coveredRealRotationAmplitude P i.val hk hk₀ hkadd hkproj hfs g).of_le (by simp)
    let G := kpRealRotationAmplitude hdiff.continuous hanti
    have hG (t : ℝ) : G (t : KPRealRotationCircle) = f (k t * g) :=
      kpRealRotationAmplitude_coe _ _ t
    refine Or.inr ⟨hn, ?_, G, (funext hG).symm, hdiff,
      finiteDimensional_kpRealRotationTranslate P i.val hkadd hkproj hg hfin hG,
      kpRealRotationTranslate_amplitude _ _⟩
    rw [kpRealRootParity_eq_zero_of_degree_two hv χ D c hn hA hχ]
    rfl

end General

namespace WeilHilbertSymbol

open NumberField KTheory Langlands.KTheory Langlands.Global
open NormalizedTwoCocycle.Extension (inl)
open scoped Real

variable {K : Type u} [Field K] [NumberField K] {m n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {v : NumberField.InfinitePlace K} (hv : v.IsReal)
  (c : ℤ)
  (hc : ∀ w : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K w)))
  (ρ : ∀ w : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K w)).ker →* rootsOfUnity n K)
  {J : ∀ w : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K w))}
  (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings w))
  (s : ∀ w : NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
  (hs : ∀ w (x : J w), (s w x).right = x.val)

local notation "D" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "P" => ArchimedeanPlaceModel.ofIsReal hv
local notation "M" => kpPowerCenterPreimage D c

/-- Rotation amplitudes in the real Weil cover for the two possible degrees. -/
def KPWeilRealQuarterTurnAmplitudeStatement : Prop :=
  (∀ w : NumberFieldPlace K, ∀ (α : TypeARoot ((m + 1) + 1)) (a b : (placeCompletion K w)ˣ),
    ρ w (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ w a b)⁻¹) →
  ∀ [TopologicalSpace E] [IsTopologicalGroup E]
    {σ : RationalGL K (m + 1) →* E} (U : UnipotentLiftFamily p σ),
    IsCoveringMap p → ∀ {i j : Fin (m + 1)}, j.val = i.val + 1 →
  ∀ (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
  ∀ (ω : (M) →* ℂˣ) (χ : HeckeCharacter K), IsKPRootPowerHeckeCharacter D c ω i j χ →
  ∀ k : ℝ → E, Continuous k → k 0 = 1 → (∀ a b, k (a + b) = k a * k b) →
    (∀ t, p (k t) = (P).inclusion (m + 1) (blockRotation (m + 1) i t)) →
  ∀ f : E → ℂ, Continuous f → IsArchimedeanSmooth p f → IsInfiniteCompactFinite p f →
    IsGenuine (inl (D).cocycle) ε f →
    IsBorelInducedLaw p U (M) (kpPowerCenterPreimage_le_borelPreimage D c) ω f →
  ∀ g : E, (P).component (p g) ∈ unitaryCompact ℝ (m + 1) →
    KPRealAngleAmplitude n (realCompletionCharacterData hv (χ.infiniteComponent v)).parity.val
      (fun t => f (k t * g))

set_option maxHeartbeats 800000 in
theorem kpWeilRealQuarterTurnAmplitude :
    KPWeilRealQuarterTurnAmplitudeStatement hζ hv c hc ρ hJ s hs := by
  intro hcoeff top tg σ U hp i j hij ε hε ω χ hχ k hk hk₀ hkadd hkproj
  have hA (b : rootsOfUnity n K) : b ^ n = 1 := Subtype.ext b.property
  refine kpRealQuarterTurnAmplitude D c hv χ U ω hζ hp hA hij hχ ε k hk hk₀ hkadd hkproj ?_
  intro hn
  subst n
  exact ⟨_, kpRealRotationMonodromy hζ hv c hc ρ hJ s hs hcoeff hij k hkadd (hkproj π),
    realRotationMonodromy_coefficient hζ hv ε hε⟩

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
