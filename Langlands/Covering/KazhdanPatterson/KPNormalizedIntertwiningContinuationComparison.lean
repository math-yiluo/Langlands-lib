import Langlands.Analysis.Meromorphic.ContinuationFactor
import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCovariance

/-!
# Comparison of normalized flat values with meromorphic continuations

The completed normalization factor is meromorphic in the unramified parameters. Scalar
meromorphic uniqueness then compares a normalized flat value with a continuation of the
intertwining integral multiplied by this factor.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Set Filter _root_.Topology Metric _root_.MeasureTheory
open Langlands.Analysis.Meromorphic Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

universe u v

section Factors

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

local notation "V" => (Fin r → ℂ)
local notation "Regular" => (Set.ofPred (IsKPIntertwiningNormalizationRegular n Λ))

private theorem isMeromorphicOn_normalizationRoot
    (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))
    {i j : Fin r} (hij : i ≠ j) :
    IsMeromorphicOn 𝓘(ℂ, V)
      (fun ν : V => Λ i j (1 + n * (ν i - ν j)) / Λ j i (1 + n * (ν j - ν i))) Regular := by
  let ℓ : V →ₗ[ℂ] ℂ := (n : ℂ) • ((LinearMap.proj i : V →ₗ[ℂ] ℂ) - LinearMap.proj j)
  let e (z : ℂ) := Λ i j (1 + z) / Λ j i (1 - z)
  have hℓ (ν : V) : ℓ ν = n * (ν i - ν j) := rfl
  have hop (ν : V) : 1 - ℓ ν = 1 + n * (ν j - ν i) := by rw [hℓ]; ring
  have hℓan (ν : V) : AnalyticAt ℂ ℓ ν := ℓ.toContinuousLinearMap.analyticAt _
  have he (z : ℂ) : MeromorphicAt e z := by
    have h₁ := ((hΛ i j hij).1 (1 + z) (mem_univ _)).comp_analyticAt
      (g := fun w : ℂ => 1 + w) (by fun_prop)
    have h₂ := ((hΛ j i hij.symm).1 (1 - z) (mem_univ _)).comp_analyticAt
      (g := fun w : ℂ => 1 - w) (by fun_prop)
    exact h₁.div h₂
  simp_rw [← hℓ, ← hop]
  change IsMeromorphicOn 𝓘(ℂ, V) (fun ν => e (ℓ ν)) Regular
  rw [isMeromorphicOn_iff]
  refine ⟨isOpen_kpIntertwiningNormalizationRegular n Λ,
    dense_kpIntertwiningNormalizationRegular n hΛ, ?_, ?_⟩
  · intro ν hν
    have h₁ : AnalyticAt ℂ (Λ i j) (1 + ℓ ν) := by
      rw [hℓ]
      exact (hν i j hij).1
    have h₂ : AnalyticAt ℂ (Λ j i) (1 - ℓ ν) := by
      rw [hop]
      exact (hν j i hij.symm).1
    have hne : Λ j i (1 - ℓ ν) ≠ 0 := by
      rw [hop]
      exact (hν j i hij.symm).2
    have h₁' := h₁.comp (f := fun y : V => 1 + ℓ y) (analyticAt_const.add (hℓan ν))
    have h₂' := h₂.comp (f := fun y : V => 1 - ℓ y) (analyticAt_const.sub (hℓan ν))
    exact (h₁'.div h₂' hne).differentiableAt.differentiableWithinAt
  · intro ν₀
    obtain ⟨k, hk⟩ := he (ℓ ν₀)
    have hnum : AnalyticAt ℂ (fun ν => (ℓ ν - ℓ ν₀) ^ k * e (ℓ ν)) ν₀ := by
      simpa only [smul_eq_mul, Function.comp_def] using hk.comp (hℓan ν₀)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnum.eventually_analyticAt
    have hd := dense_setOf_affine_ne_zero_of_exists ℓ (-ℓ ν₀) ⟨ν₀ +
      NormalizedConstantTerm.genericDirection r, by
        rw [map_add, neg_add_cancel_left, hℓ]
        exact NormalizedConstantTerm.genericDirection_sub_ne_zero n (NeZero.ne n)
          (p := (i, j)) hij⟩
    have hneBall : (ball ν₀ δ).Nonempty := nonempty_ball.mpr hδ
    obtain ⟨ν, hν, hνball⟩ := hd.exists_mem_open isOpen_ball hneBall
    have hν' : ℓ ν - ℓ ν₀ ≠ 0 := by
      simpa only [Set.mem_ofPred_eq, sub_eq_add_neg, add_comm] using hν
    refine ⟨ball ν₀ δ, isOpen_ball, (convex_ball ν₀ δ).isConnected hneBall, mem_ball_self hδ,
      fun ν => (ℓ ν - ℓ ν₀) ^ k, fun ν => (ℓ ν - ℓ ν₀) ^ k * e (ℓ ν),
      fun ν _ => (((hℓan ν).sub analyticAt_const).pow k).differentiableAt.differentiableWithinAt,
      ⟨ν, hνball, pow_ne_zero k hν'⟩,
      fun ν hν => (hball hν).differentiableAt.differentiableWithinAt, fun _ _ => rfl⟩

/-- The completed inversion product is meromorphic with the simultaneous ordered-root
regular locus as a domain of holomorphy. -/
theorem isMeromorphicOn_kpIntertwiningNormalizationFactor
    (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j)) (w : Equiv.Perm (Fin r)) :
    IsMeromorphicOn 𝓘(ℂ, V) (kpIntertwiningNormalizationFactor n Λ w) Regular := by
  classical
  have hprod (s : Finset (Fin r × Fin r)) (hs : ∀ p ∈ s, p.1 ≠ p.2) :
      IsMeromorphicOn 𝓘(ℂ, V) (fun ν : V => ∏ p ∈ s,
        Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)) / Λ p.2 p.1 (1 + n * (ν p.2 - ν p.1))) Regular := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty] using! (isMeromorphicOn_const (E := V) 1).restrict_domain
        (isOpen_kpIntertwiningNormalizationRegular n Λ)
        (dense_kpIntertwiningNormalizationRegular n hΛ) (subset_univ _)
    | insert p s hp ih =>
      have hroot := isMeromorphicOn_normalizationRoot (n := n) hΛ (hs p (Finset.mem_insert_self _ _))
      have hrest := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
      simpa only [Finset.prod_insert hp, inter_self, Pi.mul_def] using hroot.mul hrest
  exact hprod (permutationInversions r w) fun p hp =>
    ((mem_permutationInversions_iff r w p).mp hp).1.ne

end Factors

section Comparison

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "V" => (Fin r → ℂ)

/-- Comparison of the height-untwisted normalized flat value with a continuation of the
intertwining integral, on the part of the strip lying in both regular domains. -/
def KPNormalizedFlatValueContinuationComparison
    (N : Equiv.Perm (Fin r) → (E → ℂ) → E → ℂ) (l : Fin r → ℝ)
    (Λ : Fin r → Fin r → ℂ → ℂ) (w : Equiv.Perm (Fin r)) (F M : V → E → ℂ)
    (T : Set V) : Prop :=
  ∀ ν : V, (∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1) →
    ν ∈ T → IsKPIntertwiningNormalizationRegular n Λ ν →
    flatBorelFamily P (N w (F ν)) (-kpWeylParameter w ν) =
      kpIntertwiningNormalizationFactor n Λ w ν • M ν

/-- Scalar meromorphic uniqueness extends the comparison from dominant sufficiently regular
parameters to the common regular part of the normalization strip. -/
theorem IsKPNormalizedIntertwiningFamily.flatValueContinuationComparison
    (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
    (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))
    {f : E → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : V → E → ℂ} (hF : IsFlatBorelFamily P f F) (w : Equiv.Perm (Fin r))
    {M : V → E → ℂ} {T : Set V}
    (hM : letI := D.adelicTopology
      IsKPIntertwiningContinuation P (borelIntertwiningIntegral U μ w) w f M)
    (hmer : ∀ g, IsMeromorphicOn 𝓘(ℂ, V) (fun ν => M ν g) T) :
    KPNormalizedFlatValueContinuationComparison (D := D) N l Λ w F M T := by
  let := D.adelicTopology
  obtain ⟨R₀, hR₀⟩ := hM
  obtain ⟨hVo, hVne⟩ := isOpen_kpEisensteinConvergenceSet_inter_regular l R₀
  intro ν hν hνT hνreg
  funext g
  have hprod := (isMeromorphicOn_kpIntertwiningNormalizationFactor (n := n) hΛ w).mul (hmer g)
  change flatBorelFamily P (N w (F ν)) (-kpWeylParameter w ν) g =
    kpIntertwiningNormalizationFactor n Λ w ν * M ν g
  refine eqOn_of_differentiableOn_of_isMeromorphicOn
    (hN.differentiableOn_untwist hω hl hχ hχinv hΛ w hf hF g) (isOpen_strip n l)
    (convex_strip n l).isPreconnected hprod hVo hVne
    (fun s hs => mem_strip_of_dominant n hs.1) ?_ ν hν ⟨hνreg, hνT⟩
  rintro s ⟨hsdom, hsreg⟩ ⟨hsroot, -⟩
  have hI := kpNormalizedIntertwining_eq_of_isKPIntertwiningContinuation D hOpen hπ hA σ hσ μ
    hF w hR₀ hsreg
  simp only [Pi.mul_apply]
  rw [← hI]
  unfold kpNormalizedIntertwining flatBorelFamily
  rw [hN.eq_factor_mul_integral hω hl hχ hχinv hΛ w hf hF hsdom hsroot g, mul_left_comm]

end Comparison

end Langlands.KazhdanPatterson
