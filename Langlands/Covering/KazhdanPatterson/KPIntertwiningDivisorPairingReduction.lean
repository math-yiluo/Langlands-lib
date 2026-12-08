import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientStatement
import Langlands.Covering.KazhdanPatterson.KPIntertwiningDivisorPairingAbstract
import Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers
import Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist
import Langlands.Global.Factors.HeckeCompletedLFunctionPolesStatement

/-!
# The pairing of intertwining integrals on a root divisor: reduction

`kpIntertwiningDivisorPairingStatement_of_inputs` derives `KPIntertwiningDivisorPairingStatement`
from three statements: the poles of completed Hecke L-functions
(`HeckeCompletedLFunctionPolesStatement`), the normalized intertwining coefficients
(`KPNormalizedIntertwiningCoefficientStatement`) and their relation on the root divisors
(`KPNormalizedCoefficientDivisorStatement`).

`kpIntertwiningDivisorPairingProperties_of_inputs` is the same implication for a cover given by
restricted-product cocycle data, under two further hypotheses on the root characters: they exist
for every positive root, and they are multiplicative along chains `a < b < d`. Both hold for the
cover built from the Hilbert symbol of Kazhdan and Patterson. The function-theoretic argument is
`DivisorPairing.divisor_pairing_core`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

namespace DivisorPairing

/-- The strip `n⟨λ + Re ν, β⟩ > -1` for every positive root `β = (k, m)`, `k < m`, written as
`n((λ_m + Re ν_m) - (λ_k + Re ν_k)) < 1`. -/
def divisorStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}

theorem isOpen_divisorStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : IsOpen (divisorStrip n l) := by
  have h : divisorStrip n l = ⋂ k : Fin r, ⋂ m : Fin r, ⋂ (_ : k < m),
      {ν : Fin r → ℂ | (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} := by
    ext ν
    simp [divisorStrip]
  rw [h]
  refine isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun m =>
    isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt (by fun_prop) continuous_const

/-- **The residue datum of a root on its divisor.** Let `Λ` and `Λ'` be completed L-functions of
`χ` and `χ⁻¹`, and suppose `χ ‖·‖^{z₀} = 1`. Then near `δ = 0`,
`δ Λ(1 + z₀ + δ) = A(δ)` and `δ Λ'(1 - z₀ - δ) = B(δ)` with `A`, `B` analytic at `0` and
`B(0) = -A(0) ≠ 0`. Informally, with `ξ = Λ(· + z₀)` (the completed Dedekind zeta function, which
has a simple pole at `1`), the L-function values are `Λ(1 + z₀ + δ) = ξ(1 + δ)` and
`Λ'(1 - z₀ - δ) = ξ(1 - δ)` for small `δ ≠ 0`. These have poles at `δ = 0`; their multiples by `δ`
extend analytically across `δ = 0`, to `A` and `B`, with opposite nonzero values there. -/
theorem residue_datum (hK0 : HeckeCompletedLFunctionPolesStatement.{u})
    {K : Type u} [Field K] [NumberField K] {χ : HeckeCharacter K} {Λ Λ' : ℂ → ℂ}
    (hΛ : χ.IsCompletedLFunction Λ) (hΛ' : χ⁻¹.IsCompletedLFunction Λ') {z₀ : ℂ}
    (hdiv : ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ z₀ = 1) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧ A 0 ≠ 0 ∧ B 0 = -A 0 ∧
      ∀ᶠ δ in 𝓝[≠] (0 : ℂ),
        AnalyticAt ℂ Λ (1 + z₀ + δ) ∧ AnalyticAt ℂ Λ' (1 - z₀ - δ) ∧
        δ * Λ (1 + z₀ + δ) = A δ ∧ δ * Λ' (1 - z₀ - δ) = B δ := by
  obtain ⟨cc, hcc, hcc0, hccev⟩ := exists_completedLFunction_local hK0 hΛ (1 + z₀) True
    ⟨fun _ => Or.inr ((rootCharacter_one_add_eq_norm_iff χ z₀).mpr hdiv), fun _ => trivial⟩
  simp only [↓reduceIte, pow_one] at hccev
  refine ⟨fun δ => cc (1 + z₀ + δ), fun δ => -cc (1 + z₀ - δ), ?_, ?_, ?_, ?_, ?_⟩
  · exact hcc.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  · exact (hcc.comp_of_eq (analyticAt_const.sub analyticAt_id) (by simp)).neg
  · simpa using hcc0 trivial
  · simp
  · have hm : MeromorphicAt Λ (1 + z₀) := hΛ.1 _ (Set.mem_univ _)
    have hm' : MeromorphicAt Λ' (1 - z₀) := hΛ'.1 _ (Set.mem_univ _)
    have e1 := NormalizedConstantTerm.eventually_analyticAt_add_mul hm (b := 1) one_ne_zero
    have e2 := NormalizedConstantTerm.eventually_analyticAt_add_mul hm (b := -1)
      (neg_ne_zero.mpr one_ne_zero)
    have e3 := NormalizedConstantTerm.eventually_analyticAt_add_mul hm' (b := -1)
      (neg_ne_zero.mpr one_ne_zero)
    have hc1 : Continuous (fun δ : ℂ => 1 + z₀ + δ) := by fun_prop
    have hc2 : Continuous (fun δ : ℂ => 1 + z₀ - δ) := by fun_prop
    have t1 : Tendsto (fun δ : ℂ => 1 + z₀ + δ) (𝓝[≠] 0) (𝓝 (1 + z₀)) :=
      (hc1.tendsto' 0 (1 + z₀) (by simp)).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun δ : ℂ => 1 + z₀ - δ) (𝓝[≠] 0) (𝓝 (1 + z₀)) :=
      (hc2.tendsto' 0 (1 + z₀) (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [e1, e2, e3, t1.eventually hccev, t2.eventually hccev] with δ h1 h2 h3 h4 h5
    have h1' : AnalyticAt ℂ Λ (1 + z₀ + δ) := by simpa using h1
    have h2' : AnalyticAt ℂ Λ (1 + z₀ - δ) := by
      have e : 1 + z₀ - δ = 1 + z₀ + -1 * δ := by ring
      rw [e]
      exact h2
    have h3' : AnalyticAt ℂ Λ' (1 - z₀ - δ) := by
      have e : 1 - z₀ - δ = 1 - z₀ + -1 * δ := by ring
      rw [e]
      exact h3
    refine ⟨h1', h3', ?_, ?_⟩
    · have h := h4 h1'
      have e : 1 + z₀ + δ - (1 + z₀) = δ := by ring
      rw [e] at h
      exact h
    · have hrel : Λ' (1 - z₀ - δ) = Λ (1 + z₀ - δ) :=
        hΛ.inv_eq_of_onIdeles_mul_cpow_eq_one hΛ' (z := z₀) (z' := z₀)
          (fun x => by rw [hdiv x, one_mul]) (by ring) h3' h2'
      have h := h5 h2'
      have e : 1 + z₀ - δ - (1 + z₀) = -δ := by ring
      rw [e] at h
      rw [hrel]
      linear_combination -h

/-- The twisted root characters `η(a, b)(y) = χ_{ab}(y) ‖y‖^{n(x_a - x_b)}` are multiplicative
along chains `a < b < d` when the `χ_{ab}` are. -/
theorem twisted_mul {K : Type u} [Field K] [NumberField K] (n : ℕ) {r : ℕ}
    (χ : Fin r → Fin r → HeckeCharacter K)
    (hχmul : ∀ a b d : Fin r, a < b → b < d → ∀ y : Ideles K,
      ((χ a d).onIdeles y : ℂ) = (χ a b).onIdeles y * (χ b d).onIdeles y)
    (x : Fin r → ℂ) (y : Ideles K) (a b d : Fin r) (hab : a < b) (hbd : b < d) :
    ((χ a d).onIdeles y : ℂ) *
        (((IdeleAbsoluteValue.full K y : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (x a - x d)) =
      (((χ a b).onIdeles y : ℂ) *
          (((IdeleAbsoluteValue.full K y : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (x a - x b))) *
        (((χ b d).onIdeles y : ℂ) *
          (((IdeleAbsoluteValue.full K y : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (x b - x d))) := by
  have hN : (((IdeleAbsoluteValue.full K y : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (IdeleAbsoluteValue.full_pos K y).ne'
  have he : (n : ℂ) * (x a - x d) = (n : ℂ) * (x a - x b) + (n : ℂ) * (x b - x d) := by ring
  rw [hχmul a b d hab hbd y, he, Complex.cpow_add _ _ hN]
  ring

end DivisorPairing

section Properties

open DivisorPairing

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- **The pairing for `α ∈ N(w)`.** The conclusion of `KPIntertwiningDivisorPairingProperties`
for a permutation `w` with `w j < w i`, given a family of root characters `χ a b` (`a < b`)
that is multiplicative along chains, with completed L-functions `Λ a b` of `χ a b` and `Λ' a b`
of `(χ a b)⁻¹`. -/
theorem kpIntertwiningDivisorPairing_of_mem_inversions
    (hK0 : HeckeCompletedLFunctionPolesStatement.{u})
    (hCoef : KPNormalizedIntertwiningCoefficientProperties D c hOpen hπ hA σ hσ ε)
    (hDiv : KPNormalizedCoefficientDivisorProperties D c hOpen hπ hA σ hσ ε)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ)
    (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (χ : Fin r → Fin r → HeckeCharacter K)
    (hχ : ∀ a b : Fin r, a < b → IsKPRootPowerHeckeCharacter D c ω a b (χ a b))
    (hχmul : ∀ a b d : Fin r, a < b → b < d → ∀ y : Ideles K,
      ((χ a d).onIdeles y : ℂ) = (χ a b).onIdeles y * (χ b d).onIdeles y)
    (Λ Λ' : Fin r → Fin r → ℂ → ℂ)
    (hΛ : ∀ a b : Fin r, a < b → (χ a b).IsCompletedLFunction (Λ a b))
    (hΛ' : ∀ a b : Fin r, a < b → (χ a b)⁻¹.IsCompletedLFunction (Λ' a b))
    {i j : Fin r} (hij : i < j) (w : Equiv.Perm (Fin r)) (hw : w j < w i)
    (f : D.cocycle.Extension → ℂ) (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (M₁ M₂ : (Fin r → ℂ) → D.cocycle.Extension → ℂ) (D₁ D₂ : Set (Fin r → ℂ))
    (hM₁m : ∀ g : D.cocycle.Extension, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M₁ ν g) D₁)
    (hM₂m : ∀ g : D.cocycle.Extension, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M₂ ν g) D₂)
    (hM₁c : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
            IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
            letI := D.adelicTopology
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                w (F ν) g =
              borelHeightCharacter (fun k => ν (w⁻¹ k)) t * M₁ ν g)
    (hM₂c : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
            IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
            letI := D.adelicTopology
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                (w * Equiv.swap i j) (F ν) g =
              borelHeightCharacter (fun k => ν ((w * Equiv.swap i j)⁻¹ k)) t * M₂ ν g)
    (ν₁ : Fin r → ℂ)
    (hdiv : ∀ x : Ideles K, ((χ i j).onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν₁ i - ν₁ j)) = 1)
    (hstrip : ∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν₁ m).re) - (l k + (ν₁ k).re)) < 1)
    (g : D.cocycle.Extension) (t : Fin r → Ideles K)
    (ht : IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t)
    (c₁ c₂ : (Fin r → ℂ) → ℂ) (hc₁ : AnalyticAt ℂ c₁ ν₁) (hc₂ : AnalyticAt ℂ c₂ ν₁)
    (hag₁ : ∀ᶠ ν in 𝓝 ν₁, ν ∈ D₁ → M₁ ν g = c₁ ν)
    (hag₂ : ∀ᶠ ν in 𝓝 ν₁, ν ∈ D₂ → M₂ ν g = c₂ ν) :
    borelHeightCharacter (fun k => ν₁ (w⁻¹ k)) t * c₁ ν₁ +
        borelHeightCharacter (fun k => ν₁ ((w * Equiv.swap i j)⁻¹ k)) t * c₂ ν₁ = 0 := by
  obtain ⟨h₁, hh₁, hrel₁⟩ :=
    hCoef μ hμ ω l hω hl χ hχ Λ Λ' hΛ hΛ' w f hf M₁ D₁ hM₁m hM₁c g
  obtain ⟨h₂, hh₂, hrel₂⟩ :=
    hCoef μ hμ ω l hω hl χ hχ Λ Λ' hΛ hΛ' (w * Equiv.swap i j) f hf M₂ D₂ hM₂m hM₂c g
  have hht : ∀ u : Equiv.Perm (Fin r),
      Continuous (fun ν : Fin r → ℂ => borelHeightCharacter (fun k => ν (u⁻¹ k)) t) := by
    intro u
    have hlin : Differentiable ℂ (fun ν : Fin r → ℂ => fun k => ν (u⁻¹ k)) :=
      differentiable_pi.mpr fun k => differentiable_apply _
    exact ((differentiable_borelHeightCharacter t).comp hlin).continuous
  -- the twisted root characters at a point `x` of the divisor
  have hη1 : ∀ x : Fin r → ℂ, (n : ℂ) * (x i - x j) = n * (ν₁ i - ν₁ j) → ∀ y : Ideles K,
      ((χ i j).onIdeles y : ℂ) *
        (((IdeleAbsoluteValue.full K y : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (x i - x j)) = 1 := by
    intro x hx y
    rw [hx]
    exact hdiv y
  refine divisor_pairing_core n (NeZero.ne n) hij w hw Λ Λ'
    (fun p q hpq => (hΛ p q hpq).1) (fun p q hpq => (hΛ' p q hpq).1)
    (fun p q hpq a => (hΛ p q hpq).not_eventually_eq_zero a)
    (fun p q hpq a => (hΛ' p q hpq).not_eventually_eq_zero a)
    (isOpen_divisorStrip n l) (ν₁ := ν₁) hstrip
    (M₁ := fun ν => M₁ ν g) (M₂ := fun ν => M₂ ν g) (h₁ := h₁) (h₂ := h₂)
    (H₁ := fun ν => borelHeightCharacter (fun k => ν (w⁻¹ k)) t)
    (H₂ := fun ν => borelHeightCharacter (fun k => ν ((w * Equiv.swap i j)⁻¹ k)) t)
    (c₁ := c₁) (c₂ := c₂)
    ⟨(hM₁m g).1, (hM₁m g).2.1⟩ ⟨(hM₂m g).1, (hM₂m g).2.1⟩
    hh₁.continuousOn hh₂.continuousOn (hht w) (hht _)
    hrel₁ hrel₂ ?_ (residue_datum hK0 (hΛ i j hij) (hΛ' i j hij) hdiv) ?_ ?_ hc₁ hc₂ hag₁ hag₂
  · -- the relation of the coefficients on the divisor
    intro ν hν hνdiv
    exact hDiv μ hμ ω l hω hl χ hχ Λ Λ' hΛ hΛ' i j hij w f hf M₁ M₂ D₁ D₂ hM₁m hM₂m hM₁c hM₂c
      g t ht h₁ h₂ hh₁ hh₂ hrel₁ hrel₂ ν hν (hη1 ν hνdiv)
  · -- invariance of the factors under the root reflection
    intro x hx p q hpq hne hs
    have key : ∀ y : Ideles K,
        ((χ (Equiv.swap i j p) (Equiv.swap i j q)).onIdeles y : ℂ) *
            (((IdeleAbsoluteValue.full K y : ℝ≥0) : ℝ) : ℂ) ^
              ((n : ℂ) * (x (Equiv.swap i j p) - x (Equiv.swap i j q))) =
          ((χ p q).onIdeles y : ℂ) *
            (((IdeleAbsoluteValue.full K y : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (x p - x q)) :=
      fun y => eta_swap hij (fun a b => ((χ a b).onIdeles y : ℂ) *
          (((IdeleAbsoluteValue.full K y : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (x a - x b)))
        (fun a b d hab hbd => twisted_mul n χ hχmul x y a b d hab hbd) (hη1 x hx y)
        p q hpq hne hs
    refine ⟨fun ha hb => ?_, fun ha hb => ?_⟩
    · exact (hΛ p q hpq).eq_of_onIdeles_mul_cpow (hΛ _ _ hs) key (by ring) ha hb
    · exact (hΛ' p q hpq).inv_eq_of_onIdeles_mul_cpow (hΛ' _ _ hs) key (by ring) ha hb
  · -- the factors of `(i, k)` and `(k, j)` for `i < k < j`
    intro x hx k hik hkj
    have hprod : ∀ y : Ideles K,
        (((χ i k).onIdeles y : ℂ) *
            (((IdeleAbsoluteValue.full K y : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (x i - x k))) *
          (((χ k j).onIdeles y : ℂ) *
            (((IdeleAbsoluteValue.full K y : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (x k - x j))) = 1 :=
      fun y => (twisted_mul n χ hχmul x y i k j hik hkj).symm.trans (hη1 x hx y)
    refine ⟨fun ha hb => ?_, fun ha hb => ?_⟩
    · exact (hΛ k j hkj).inv_eq_of_onIdeles_mul_cpow_eq_one (hΛ' i k hik)
        (z := (n : ℂ) * (x k - x j)) (z' := (n : ℂ) * (x i - x k)) hprod (by ring) ha hb
    · exact (hΛ i k hik).inv_eq_of_onIdeles_mul_cpow_eq_one (hΛ' k j hkj)
        (z := (n : ℂ) * (x i - x k)) (z' := (n : ℂ) * (x k - x j))
        (fun y => by rw [mul_comm]; exact hprod y) (by ring) ha hb

open Classical in
/-- The poles of completed Hecke L-functions, the normalized intertwining coefficients and their
relation on the root divisors imply the pairing of the continued intertwining integrals on the
root divisors, for a cover given by restricted-product cocycle data whose root characters exist
for every positive root (`hRoot`) and are multiplicative along chains `a < b < d` (`hMul`). -/
theorem kpIntertwiningDivisorPairingProperties_of_inputs
    (hK0 : HeckeCompletedLFunctionPolesStatement.{u})
    (hCoef : KPNormalizedIntertwiningCoefficientProperties D c hOpen hπ hA σ hσ ε)
    (hDiv : KPNormalizedCoefficientDivisorProperties D c hOpen hπ hA σ hσ ε)
    (hRoot : ∀ ω : kpPowerCenterPreimage D c →* ℂˣ, IsKPEisensteinCharacter D c σ ε ω →
      ∀ a b : Fin r, a < b → ∃ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω a b χ)
    (hMul : ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (χ₁ χ₂ χ₃ : HeckeCharacter K)
      (a b d : Fin r), a < b → b < d →
      IsKPRootPowerHeckeCharacter D c ω a d χ₁ → IsKPRootPowerHeckeCharacter D c ω a b χ₂ →
      IsKPRootPowerHeckeCharacter D c ω b d χ₃ →
      ∀ y : Ideles K, (χ₁.onIdeles y : ℂ) = χ₂.onIdeles y * χ₃.onIdeles y) :
    KPIntertwiningDivisorPairingProperties D c hOpen hπ hA σ hσ ε := by
  intro μ hμ ω l hω hl i j hij χ hχ w f hf M₁ M₂ D₁ D₂ hM₁m hM₂m hM₁c hM₂c ν₁ hdiv hstrip g t ht
    c₁ c₂ hc₁ hc₂ hag₁ hag₂
  -- a family of root characters through `χ`
  choose χ₀ hχ₀ using hRoot ω hω
  let χf : Fin r → Fin r → HeckeCharacter K := fun a b =>
    if a = i ∧ b = j then χ else if hab : a < b then χ₀ a b hab else 1
  have hχfij : χf i j = χ := by simp [χf]
  have hχf : ∀ a b : Fin r, a < b → IsKPRootPowerHeckeCharacter D c ω a b (χf a b) := by
    intro a b hab
    by_cases h : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h
      rw [hχfij]
      exact hχ
    · simp only [χf, h, hab, ↓reduceIte, ↓reduceDIte]
      exact hχ₀ a b hab
  have hχfmul : ∀ a b d : Fin r, a < b → b < d → ∀ y : Ideles K,
      ((χf a d).onIdeles y : ℂ) = (χf a b).onIdeles y * (χf b d).onIdeles y :=
    fun a b d hab hbd y =>
      hMul ω _ _ _ a b d hab hbd (hχf a d (hab.trans hbd)) (hχf a b hab) (hχf b d hbd) y
  choose Λ hΛ using fun a b => HeckeCharacter.exists_isCompletedLFunction (χf a b)
  choose Λ' hΛ' using fun a b => HeckeCharacter.exists_isCompletedLFunction (χf a b)⁻¹
  have hdiv' : ∀ x : Ideles K, ((χf i j).onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν₁ i - ν₁ j)) = 1 := by
    rw [hχfij]
    exact hdiv
  by_cases hw : w j < w i
  · exact kpIntertwiningDivisorPairing_of_mem_inversions D c hOpen hπ hA σ hσ ε hK0 hCoef hDiv
      μ hμ ω l hω hl χf hχf hχfmul Λ Λ' (fun a b _ => hΛ a b) (fun a b _ => hΛ' a b) hij w hw
      f hf M₁ M₂ D₁ D₂ hM₁m hM₂m hM₁c hM₂c ν₁ hdiv' hstrip g t ht c₁ c₂ hc₁ hc₂ hag₁ hag₂
  · -- otherwise `α ∈ N(w s)`, and `(w s) s = w`
    have hw' : (w * Equiv.swap i j) j < (w * Equiv.swap i j) i := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      rcases lt_or_gt_of_ne (fun h => hij.ne (w.injective h)) with h | h
      · exact h
      · exact absurd h hw
    have e : w * Equiv.swap i j * Equiv.swap i j = w := Equiv.mul_swap_mul_self i j w
    have h := kpIntertwiningDivisorPairing_of_mem_inversions D c hOpen hπ hA σ hσ ε hK0 hCoef hDiv
      μ hμ ω l hω hl χf hχf hχfmul Λ Λ' (fun a b _ => hΛ a b) (fun a b _ => hΛ' a b) hij
      (w * Equiv.swap i j) hw' f hf M₂ M₁ D₂ D₁ hM₂m hM₁m hM₂c (by rw [e]; exact hM₁c) ν₁
      hdiv' hstrip g t ht c₂ c₁ hc₂ hc₁ hag₂ hag₁
    rw [e] at h
    rw [add_comm]
    exact h

end Properties

/-- The pairing of the continued intertwining integrals of Kazhdan and Patterson on the root
divisors (`KPIntertwiningDivisorPairingStatement`) follows from the poles of completed Hecke
L-functions (`HeckeCompletedLFunctionPolesStatement`), the normalized intertwining coefficients
(`KPNormalizedIntertwiningCoefficientStatement`) and their relation on the root divisors
(`KPNormalizedCoefficientDivisorStatement`). -/
theorem kpIntertwiningDivisorPairingStatement_of_inputs
    (hK0 : HeckeCompletedLFunctionPolesStatement.{u})
    (hCoef : KPNormalizedIntertwiningCoefficientStatement.{u})
    (hDiv : KPNormalizedCoefficientDivisorStatement.{u}) :
    KPIntertwiningDivisorPairingStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  have hA0 : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a =>
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  refine kpIntertwiningDivisorPairingProperties_of_inputs _ c hOpen hπ _ _ _ ε hK0
    (hCoef K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hDiv K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (fun ω hω a b hab =>
      kpWeil_exists_isKPRootPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ _
        (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
        ε ω hω hab.ne) ?_
  intro ω χ₁ χ₂ χ₃ a b d hab hbd h₁ h₂ h₃ y
  have hE : kpRootPowerElement (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
      c hA0 a d y =
      kpRootPowerElement (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
          c hA0 a b y *
        kpRootPowerElement (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
          c hA0 b d y :=
    Subtype.ext (kpWeil_kpRootPowerLift_mul_root hζ c hc ρ hJ s hs hcoeff hab.ne hbd.ne
      (hab.trans hbd).ne y)
  rw [h₁.onIdeles_eq _ c hA0 y, hE, map_mul, Units.val_mul, h₂.onIdeles_eq _ c hA0 y,
    h₃.onIdeles_eq _ c hA0 y]

end Langlands.KazhdanPatterson
