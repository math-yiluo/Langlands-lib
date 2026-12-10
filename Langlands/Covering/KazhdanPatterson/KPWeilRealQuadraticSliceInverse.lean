import Langlands.Covering.KazhdanPatterson.KPRealQuadraticPlaceNormalization
import Langlands.Covering.KazhdanPatterson.KPRealRotationMonodromy

/-! # Opposite real quarter turns in the quadratic Weil cover -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open NumberField KTheory Langlands.KTheory Langlands.Global
open Langlands.Archimedean Langlands.Archimedean.RealBlockRotation Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Global.HeckeFunctionalEquation
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical Real

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {m : ℕ}
  (hζ : (primitiveRoots 2 K).Nonempty) {v : NumberField.InfinitePlace K} (hv : v.IsReal)
  (c : ℤ)
  (hc : ∀ w : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K w)))
  (ρ : ∀ w : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K w)).ker →* rootsOfUnity 2 K)
  {J : ∀ w : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K w))}
  (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) 2,
    J w = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings w))
  (s : ∀ w : NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
  (hs : ∀ w (x : J w), (s w x).right = x.val)

local notation "D" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "P" => ArchimedeanPlaceModel.ofIsReal hv
local notation "M" => kpPowerCenterPreimage D c
local notation "V" => (Fin (m + 1) → ℂ)
local notation "ε₂" => MulEquiv.symm (realPlaceRootsEquiv hζ hv) realQuadraticNegOne

set_option maxHeartbeats 800000 in
/-- In the quadratic Weil cover, the holomorphic real-place normalizations
at the opposite quarter turns compose to twice the input on an orthogonal
rotation slice when the first value gives the second flat amplitude. -/
def KPWeilRealQuadraticSliceInverseStatement : Prop :=
  (∀ w : NumberFieldPlace K, ∀ (α : TypeARoot ((m + 1) + 1)) (a b : (placeCompletion K w)ˣ),
    ρ w (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ w a b)⁻¹) →
  ∀ [TopologicalSpace E] [IsTopologicalGroup E]
    {σ : RationalGL K (m + 1) →* E} (U : UnipotentLiftFamily p σ),
    IsCoveringMap p → ∀ {i j : Fin (m + 1)} (_hij : j.val = i.val + 1),
  ∀ (ε : rootsOfUnity 2 K →* ℂˣ), Function.Injective ε →
  ∃ (k x : ℝ → E), Continuous k ∧ k 0 = 1 ∧ (∀ a b, k (a + b) = k a * k b) ∧
    (∀ t, p (k t) = (P).inclusion (m + 1) (blockRotation (m + 1) i t)) ∧
    (∀ t, p (x t) = (P).inclusion (m + 1) (Matrix.GeneralLinearGroup.transvection i j
      (by omega) t)) ∧
    (∀ t, ∃ (b e : ℕ) (h : b + e = m + 1) (y : AdelicBlockUnipotent K b e),
      x t = U.lift h y) ∧
    k (2 * π) = inl (D).cocycle ε₂ ∧
    ∀ {ω ω' : (M) →* ℂˣ} {χ χ' : HeckeCharacter K},
      IsKPRootPowerHeckeCharacter D c ω i j χ → IsKPRootPowerHeckeCharacter D c ω' i j χ' →
    ∀ (f f' : E → ℂ), IsArchimedeanSmooth p f → IsArchimedeanSmooth p f' →
      IsGenuine (inl (D).cocycle) ε f → IsGenuine (inl (D).cocycle) ε f' →
      (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
        (kpEisensteinTwist D c ν ω) (flatBorelFamily p f ν)) →
      (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
        (kpEisensteinTwist D c ν ω') (flatBorelFamily p f' ν)) →
    ∀ (g : E), (P).component (p g) ∈ unitaryCompact ℝ (m + 1) →
    ∀ (z z' : ℂ → V), Differentiable ℂ z → Differentiable ℂ z' →
      (∀ u, (realCompletionCharacterData hv (χ.infiniteComponent v)).exponent / 2 +
        (z u i - z u j) = u) →
      (∀ u, (realCompletionCharacterData hv (χ'.infiniteComponent v)).exponent / 2 +
        (z' u i - z' u j) = u) →
    ∃ (N N' : ℂ → E → ℂ),
      IsKPRealRotationLocalNormalization k x 0 (fun u => kpRealRotationFlatFamily p f g (z u)) N g ∧
      IsKPRealRotationLocalNormalization k x (-π)
        (fun u => kpRealRotationFlatFamily p f' g (z' u)) N' g ∧
      ∀ u : ℂ, -(1 / 2 : ℝ) < u.re → u.re < 1 / 2 →
        (∀ t : ℝ, N u (k t * g) = f' (k t * g)) → N' (-u) g = 2 * f g

set_option maxHeartbeats 800000 in
theorem kpWeilRealQuadraticSliceInverse :
    KPWeilRealQuadraticSliceInverseStatement hζ hv c hc ρ hJ s hs := by
  intro hcoeff coverTopology coverTopGroup σ U hp i j hij ε hε
  obtain ⟨k, x, a, hkcont, hk₀, hk, hkproj, hxcont, hx₀, hxproj, hx,
    hacont, ha₀, ha, haproj, hchart⟩ := kpAdelicRealAngleChart P U hp hij
  have hfull := kpRealRotationMonodromy hζ hv c hc ρ hJ s hs hcoeff hij k hk (hkproj π)
  have hε₂ := realRotationMonodromy_coefficient hζ hv ε hε
  have hA (b : rootsOfUnity 2 K) : b ^ 2 = 1 := Subtype.ext b.property
  refine ⟨k, x, hkcont, hk₀, hk, hkproj, hxproj, hx, hfull, ?_⟩
  intro ω ω' χ χ' hχ hχ' f f' hf hf' hgen hgen' hind hind' g hg z z' hzd hzd' hz hz'
  have hpos : p (k (π / 2 + 0)) = (P).inclusion (m + 1)
      (permutation (m + 1) ℝ (Equiv.swap i j) *
        Iwasawa.diagonalUnits (fun a => if a = j then -1 else 1)) := by
    rw [add_zero, hkproj, blockRotation_quarterTurn hij]
  have hneg : p (k (π / 2 + -π)) = (P).inclusion (m + 1)
      (permutation (m + 1) ℝ (Equiv.swap i j) *
        Iwasawa.diagonalUnits (fun a => if a = i then -1 else 1)) := by
    rw [show (π / 2 + -π : ℝ) = -(π / 2) by ring, hkproj, blockRotation_neg_quarterTurn hij]
  obtain ⟨N, hN⟩ := kpRealQuadraticPlaceNormalization D c hv χ U hζ hp hA hij hχ
    k x 0 _ hpos hxproj hx f hf hind g z hzd hz
  obtain ⟨N', hN'⟩ := kpRealQuadraticPlaceNormalization D c hv χ' U hζ hp hA hij hχ'
    k x (-π) _ hneg hxproj hx f' hf' hind' g z' hzd' hz'
  exact ⟨N, N', hN, hN', kpRealQuadraticFlatSliceInverse D c hv U
    hζ hA hp hij k x a hkcont hk₀ hk hkproj hxcont hx₀ hxproj hx hacont ha₀ ha haproj hchart
    ε ε₂ hfull hε₂ hχ hχ' f f' hf hf' hgen hgen' hind hind' g hg z z' hz hz' N N' hN hN'⟩
