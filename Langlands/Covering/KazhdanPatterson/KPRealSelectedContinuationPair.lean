import Langlands.Covering.KazhdanPatterson.KPRealQuarterTurnFlatInverse
import Langlands.Covering.KazhdanPatterson.KPRealQuarterTurnAmplitude

/-! # Opposite selected real continuations from adelic rotation slices -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open Langlands.Archimedean Langlands.Archimedean.RealBlockRotation
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open NormalizedTwoCocycle.Extension (inl sectionMap)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1)
  {v₀ : NumberField.InfinitePlace K} (hv : v₀.IsReal) (S : Finset (Langlands.Global.FinitePlace K))
  {i j : Fin (m + 1)} (hij : i.val + 1 = j.val)

private local instance (s : Langlands.Global.FinitePlace K) : MeasurableSpace (FiniteCompletion K s) := borel _
private local instance (s : NumberField.InfinitePlace K) : MeasurableSpace s.Completion := borel _

local notation "r" => (m + 1)
local notation "E" => D.cocycle.Extension
local notation "L" => D.RestrictedLocalCovers
local notation "p" => kpNumberFieldAdelicProjection D
local notation "w" => simpleReflection i j
local notation "q" => (Sum.inl ⟨v₀, hv⟩ : ArchimedeanPlaceIndex K)
local notation "qS" => kpSelectedInfiniteCoverPlace S v₀
local notation "v∞" => (Sum.inr v₀ : KTheory.NumberFieldPlace K)
local notation "E₀" => (D.localCocycle v∞).Extension
local notation "P" => ArchimedeanPlaceModel.ofIsReal hv
local notation "W" => (P).coveredFactor p
local notation "Q" => (P).coveredFactorProjection p
local notation "ι" => (W).subtype
local notation "emb" => (show E₀ →* W from kpSelectedArchimedeanEmbedding q D)
local notation "liftU" => (show upperUnipotent r ℝ →* W from kpArchimedeanUpperSplitting D hA q)
open Langlands.GeneralLinear.PositiveSpherical Langlands.Global.PrimitiveAdelicHeight
open scoped NNReal

local notation "V" => (Fin r → ℂ)
local notation "root" => (fun t : ℝ => liftU (kpRealSimpleRoot hij t))
local notation "loc" => D.localEmbedding v∞
local notation "gap" => (fun ν : V => (n : ℂ) * (ν i - ν j))
local notation "heightE" => (fun (ν : V) (x : E) => borelIwasawaHeightCharacter ν (p x))
local notation "haarS" => (fun μ => kpSelectedProductHaar S μ (kpSelectedCoverIndex S qS))
local notation "evS" => (fun x : L => x v∞)
local notation "Jturn" => (fun (b : W) (f : E → ℂ) (ν : V) (x : E) (t : ℝ) =>
  let y := ι (b * root t) * x
  heightE ν y * f y)

open NumberField Langlands.Global.HeckeFunctionalEquation
open scoped Real

variable (c : ℤ) (χ : HeckeCharacter K)
local notation "M" => kpPowerCenterPreimage D c
local notation "dᵥ" => realCompletionCharacterData hv (χ.infiniteComponent v₀)
local notation "height" => kpLocalHeightCharacter D

/-- The selected local integrals at the given Weyl representative and its inverse
compose to the degree times the height-twisted initial slice. -/
def KPRealSelectedContinuationPairStatement (_hij : i.val + 1 = j.val) : Prop :=
  (primitiveRoots n K).Nonempty →
  ∀ [TopologicalSpace E] [IsTopologicalGroup E] {σ : RationalGL K r →* E}
    (U : UnipotentLiftFamily p σ), IsCoveringMap p →
  ∀ ω : M →* ℂˣ, IsKPRootPowerHeckeCharacter D c ω i j χ →
  ∀ (μ : ∀ s : S, Measure (FiniteCompletion K s.val)) (a : L),
    Q (emb (a v∞)) = (permutation r ℝ w)⁻¹ →
  ∀ f : E → ℂ, Continuous f → IsArchimedeanSmooth p f →
    (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν ω) (flatBorelFamily p f ν)) →
    (∀ k : ℝ → E, Continuous k → k 0 = 1 → (∀ s t, k (s + t) = k s * k t) →
      (∀ t, p (k t) = (P).inclusion r (blockRotation r i t)) →
      ∀ g : E, (P).component (p g) ∈ unitaryCompact ℝ r →
        KPRealAngleAmplitude n (dᵥ).parity.val (fun t => f (k t * g))) →
    let φ := f ∘ loc
    let d := dᵥ
    ∃ F : V → E₀ → ℂ, IsKPSelectedLocalContinuation (haarS μ) gap d.exponent.re
      d.lFactor.denominator F evS (fun ν x => kpAdjacentSelectedLocalKernel D hA S ν w a x qS φ) ∧
      ∀ ν : V, -1 < d.exponent.re + (gap ν).re → d.exponent.re + (gap ν).re < 1 →
        let ν' := kpWeylParameter w ν
        let φ' := fun y => (height ν' v∞ y)⁻¹ * F ν y
        ∃ F' : V → E₀ → ℂ,
          IsKPSelectedLocalContinuation (haarS μ) gap (-d.exponent.re)
            d.inverse.lFactor.denominator F' evS
            (fun η x => kpAdjacentSelectedLocalKernel D hA S η w a⁻¹ x qS φ') ∧
          ∀ y, F' ν' y = n * (height ν v∞ y * φ y)

set_option maxHeartbeats 1500000 in
theorem kpRealSelectedContinuationPair :
    KPRealSelectedContinuationPairStatement D hA hv S c χ hij := by
  intro hζ top tg σ U hp ω hχ μ a ha f hfc hfs hind hamp φ d
  obtain ⟨k, x, b, hk, hk₀, hkadd, hkproj, hx, hx₀, hxproj, hxU, hb, hb₀, hbadd, hbproj, hchart⟩ :=
    kpAdelicRealAngleChart P U hp hij.symm
  obtain ⟨N, hN, hinv⟩ := kpRealQuarterTurnFlatInverse D c hv χ U ω hζ hp hA hij.symm hχ
    k x b hk hk₀ hkadd hkproj hx hx₀ hxproj hxU hb hb₀ hbadd hbproj hchart f hfc hfs hind
    (hamp k hk hk₀ hkadd hkproj)
  let k₀ : W := ⟨k (π / 2), ⟨_, (hkproj _).symm⟩⟩
  have hk₀' : Q k₀ = blockRotation r i (π / 2) := by
    change (P).component (p (k (π / 2))) = _
    rw [hkproj, (P).component_inclusion]
  have he (t : ℝ) : x t = ι (root t) :=
    (kpRealSimpleRootLift_eq_of_block D hv U hA hij.symm hxproj hxU t).trans
      (kpRealSimpleRootLift_eq_selected D hv hA hij t)
  have hN' : IsKPSelectedLocalContinuation volume gap d.exponent.re d.lFactor.denominator
      N id (Jturn k₀ f) := by
    have heq : Jturn k₀ f = fun η g t => flatBorelFamily p f η (k (π / 2) * x t * g) := by
      funext η g t
      rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, he]
      dsimp only
      rw [map_mul ι]
      rfl
    rw [heq]
    exact hN
  obtain ⟨hF, hF'⟩ := kpRealSelectedQuarterTurn D hA hv S hij μ a k₀ hk₀' ha d.exponent.re
    d.lFactor.denominator d.inverse.lFactor.denominator f N hN'
  refine ⟨_, hF, ?_⟩
  intro ν hν hν₁ ν' φ'
  have hi : ν' i = ν j := by simp [ν', kpWeylParameter, simpleReflection]
  have hj : ν' j = ν i := by simp [ν', kpWeylParameter, simpleReflection]
  obtain ⟨N', hNrev, hval⟩ := hinv ν ν' hi hj hν hν₁
  have hrev : IsKPSelectedLocalContinuation volume gap (-d.exponent.re)
      d.inverse.lFactor.denominator N' id (Jturn k₀⁻¹ (fun y => (heightE ν' y)⁻¹ * N ν y)) := by
    have heq : Jturn k₀⁻¹ (fun y => (heightE ν' y)⁻¹ * N ν y) = fun η g t =>
        let y := (k (π / 2))⁻¹ * x t * g
        heightE η y * (heightE ν' y)⁻¹ * N ν y := by
      funext η g t
      dsimp only
      rw [he, map_mul ι, map_inv ι, mul_assoc (borelIwasawaHeightCharacter η _)]
      rfl
    rw [heq]
    exact hNrev
  refine ⟨_, hF' ν ν' N' hrev, ?_⟩
  intro y
  have h := hval (loc y)
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter] at h
  exact h

end Langlands.KazhdanPatterson
