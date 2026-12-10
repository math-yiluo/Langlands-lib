import Langlands.Covering.KazhdanPatterson.KPAdelicPowerLiftComparison
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCocycleStatement
import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceHaar
import Langlands.Covering.KazhdanPatterson.KPSimpleDivisorContinuation
import Langlands.Global.Factors.HeckeTrivialFunctionalEquation

/-! # Reduction of the simple-root identity to the Euler-normalized integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open Filter _root_.MeasureTheory NumberField KTheory Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Global.HeckeFunctionalEquation
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u

/-- The integral input for continuation at a base section with trivial simple-root
character. The Euler-normalized integral agrees with a holomorphic function `J`
in a right half-plane, and the real right limit of `J` is the section value divided
by the selected-place covolume. -/
def KPSimpleDivisorEulerIntegralWithExponentStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J₀ : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J₀ v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J₀ v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J₀ v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection r K)),
    let D := kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
    ∀ [∀ v, TopologicalSpace (D.localCocycle v).Extension]
      [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
      (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
      (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
      (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
    let σ := kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
    let hσ := kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
    let hA : ∀ a : rootsOfUnity n K, a ^ n = 1 :=
      fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
    ∀ (μ : @Measure (Adeles K) (borel (Adeles K))), IsCovolumeOneAdeleHaar μ →
    ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ), IsKPEisensteinCharacter D c σ ε ω →
    ∀ (l : Fin r → ℝ), IsKPEisensteinExponent D c ω l →
    ∀ (i j : Fin r), j.val = i.val + 1 →
      IsKPRootPowerHeckeCharacter D c ω i j 1 →
    ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
    ∀ (Λ : ℂ → ℂ), (1 : HeckeCharacter K).IsCompletedLFunction Λ →
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J {z : ℂ | 0 < z.re} ∧
      Tendsto (fun u : ℝ => J (u : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 ((kpSelectedPlaceCovolume K : ℂ)⁻¹ * f g)) ∧
      ∃ B : ℝ, ∀ z : ℂ, B < z.re →
        letI := D.adelicTopology
        Λ (1 + z) * borelIntertwiningIntegral
          (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ (Equiv.swap i j)
          (flatBorelFamily (kpNumberFieldAdelicProjection D) f (kpSimpleDivisorParameter n z)) g =
          Λ z * J z

/-- The flat simple-divisor identity follows from the Euler-normalized integral input. -/
def KPSimpleDivisorRebaseWithExponentStatement : Prop :=
  KPSimpleDivisorEulerIntegralWithExponentStatement.{u} → KPNormalizedIntertwiningSimpleDivisorStatement.{u}

/-- Absorb the base parameter into the inducing character before applying continuation. -/
theorem kpSimpleDivisorRebaseWithExponent : KPSimpleDivisorRebaseWithExponentStatement.{u} := by
  intro hEuler K _ _ n _ hζ r c hc ρ J₀ hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
    μ hμ N hN ω l hω hl i j hij χ hχ f hf F hF ν hstrip hdiv
  classical
  let D := kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  let hσ := kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
  let hA : ∀ a : rootsOfUnity n K, a ^ n = 1 :=
    fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  let ω' := kpEisensteinTwist D c ν ω
  let l' : Fin r → ℝ := fun k => l k + (ν k).re
  let f' := flatBorelFamily (kpNumberFieldAdelicProjection D) f ν
  rw [hF.eq_flatBorelFamily]
  change N (Equiv.swap i j) f' = f'
  have hω' : IsKPEisensteinCharacter D c σ ε ω' :=
    IsKPEisensteinCharacter.twist D c hOpen hπ hσ hω ν
  have hl' : IsKPEisensteinExponent D c ω' l' := IsKPEisensteinExponent.twist D c hl ν
  have hf' : f' ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω' :=
    flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf ν
  have hijlt : i < j := by
    change i.val < j.val
    omega
  have hχexist (k m : Fin r) (hkm : k < m) :
      ∃ χk : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω' k m χk :=
    kpWeil_exists_isKPRootPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε
      ω' hω' (ne_of_lt hkm)
  let χ' (k m : Fin r) : HeckeCharacter K := if h : k < m then (hχexist k m h).choose else 1
  have hχ' (k m : Fin r) (hkm : k < m) : IsKPRootPowerHeckeCharacter D c ω' k m (χ' k m) := by
    simpa only [χ', dite_eq_left hkm] using (hχexist k m hkm).choose_spec
  have htriv : χ' i j = 1 := by
    apply HeckeCharacter.ext_onIdeles
    intro x
    rw [(hχ' i j hijlt).onIdeles_eq D c hA,
      kpAdelicPowerLiftComparison hζ c hc ρ hJ s hs hcoeff (ne_of_lt hijlt) x,
      kpEisensteinTwist_powerCoroot_eq_one_of_divisor hζ c hc ρ hJ s hs hcoeff
        (ne_of_lt hijlt) hχ hdiv x]
    rfl
  have hχ1 : IsKPRootPowerHeckeCharacter D c ω' i j 1 := htriv ▸ hχ' i j hijlt
  obtain ⟨Λ, E₀, hΛ, hΛnz, hE₀, _, hEzero, hFE⟩ := heckeTrivialFunctionalEquation K
  funext g
  obtain ⟨J, hJhol, hlim, hmatch⟩ :=
    hEuler K n hζ r c hc ρ J₀ hJ s hs hcoeff hTor hOpen hπ ε hε μ hμ ω' hω' l' hl'
      i j hij hχ1 f' hf' g Λ hΛ
  have h := kpSimpleDivisorContinuation D c hOpen hπ hA σ hσ ε μ N hN ω' l' hω' hl'
    i j hij χ' hχ' htriv f' hf' g hstrip Λ E₀ hΛ hΛnz hE₀ hFE J _ hJhol hlim hmatch
  have hEvol : E₀ 0 = (kpSelectedPlaceCovolume K : ℂ) := by
    exact hEzero
  have hvol : (kpSelectedPlaceCovolume K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr kpSelectedPlaceCovolume_pos.ne'
  rw [h, hEvol, ← mul_assoc, mul_inv_cancel₀ hvol, one_mul]

end Langlands.KazhdanPatterson.WeilHilbertSymbol
