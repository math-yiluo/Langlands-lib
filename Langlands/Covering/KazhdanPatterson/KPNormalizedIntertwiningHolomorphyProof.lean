import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningStatement
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningKFiniteStatement
import Langlands.Global.Factors.HeckeCompletedLFunctionDual

/-!
# Holomorphy of the L-normalized Kazhdan–Patterson intertwining integrals

`KPNormalizedIntertwiningHolomorphyProperties` follows from
`KPNormalizedIntertwiningCoefficientProperties` and Hecke's functional equation. The former gives
a function `h`, holomorphic on the strip `n⟨λ + Re ν, β⟩ > -1` (every positive root `β`), with
`(∏_{α ∈ N(w)} Λ_α(1 + z_α(ν))) M ν g = (∏_{α ∈ N(w)} Λ'_α(1 - z_α(ν))) h ν`, where `Λ'_α` is a
completed L-function of `χ_α⁻¹`. The theorem
`HeckeCharacter.IsCompletedLFunction.exists_inv_one_sub` chooses `Λ'_α` with
`Λ'_α(1 - z) = e_α(z) Λ_α(z)` for an entire `e_α` at every `z` in the relevant half-plane where
`Λ_α` is holomorphic. The neighbourhood `W` of `ν₀` is the strip, which contains every `ν₀` with
`λ + Re ν₀` in the closed dominant chamber, and the holomorphic function is
`(∏_{α ∈ N(w)} e_α(z_α(ν))) h ν`. Applying this argument to the underlying inducing section
gives `kpNormalizedIntertwiningHolomorphyKFinite` for compact-finite sections.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

/-- The strip `n⟨λ + Re ν, β⟩ > -1` (every positive root `β`) is open. -/
theorem isOpen_kpCoefficientStrip {r : ℕ} (n : ℕ) (l : Fin r → ℝ) :
    IsOpen {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
      (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} := by
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun m =>
    isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt (by fun_prop) continuous_const

section Properties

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

/-- The normalized intertwining coefficients give the holomorphy of the L-normalized continued
intertwining integrals near the closed positive chamber. -/
theorem kpNormalizedIntertwiningHolomorphyProperties_of_coefficientProperties
    (hcoef : KPNormalizedIntertwiningCoefficientProperties D c hOpen hπ hA σ hσ ε) :
    KPNormalizedIntertwiningHolomorphyProperties D c hOpen hπ hA σ hσ ε := by
  classical
  intro μ hμ ω l hω hl χ hχ Λ hΛ w f hf M DM hM hcomp ν₀ hν₀
  have hdual : ∀ i j : Fin r, ∃ Λ' e : ℂ → ℂ, i < j →
      (χ i j)⁻¹.IsCompletedLFunction Λ' ∧ Differentiable ℂ e ∧
        ∀ z : ℂ, -1 - (n : ℝ) * (l i - l j) < z.re → AnalyticAt ℂ (Λ i j) z →
          AnalyticAt ℂ Λ' (1 - z) ∧ Λ' (1 - z) = e z * Λ i j z := by
    intro i j
    by_cases hij : i < j
    · obtain ⟨Λ', e, h1, h2, h3⟩ :=
        (hΛ i j hij).exists_inv_one_sub (-1 - (n : ℝ) * (l i - l j))
      exact ⟨Λ', e, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h => absurd h hij⟩
  choose Λ' e hΛ' using hdual
  refine ⟨{ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
      (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}, ?_, fun g => ?_⟩
  · refine (isOpen_kpCoefficientStrip n l).mem_nhds fun k m hkm => ?_
    have h1 := hν₀ k m hkm
    have h2 : (n : ℝ) * ((l m + (ν₀ m).re) - (l k + (ν₀ k).re)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)
    linarith
  obtain ⟨h, hhd, hheq⟩ := hcoef μ hμ ω l hω hl χ hχ Λ Λ' hΛ
    (fun i j hij => (hΛ' i j hij).1) w f hf M DM hM hcomp g
  refine ⟨fun ν => (∏ p ∈ Finset.univ.filter
      (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
      e p.1 p.2 ((n : ℂ) * (ν p.1 - ν p.2))) * h ν, ?_, ?_⟩
  · have hprod : Differentiable ℂ fun ν : Fin r → ℂ => ∏ p ∈ Finset.univ.filter
        (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
        e p.1 p.2 ((n : ℂ) * (ν p.1 - ν p.2)) := by
      have he : ∀ p ∈ Finset.univ.filter
          (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
          Differentiable ℂ fun ν : Fin r → ℂ => e p.1 p.2 ((n : ℂ) * (ν p.1 - ν p.2)) :=
        fun p hp => (hΛ' p.1 p.2 (Finset.mem_filter.mp hp).2.1).2.1.comp
          (by fun_prop : Differentiable ℂ fun ν : Fin r → ℂ => (n : ℂ) * (ν p.1 - ν p.2))
      intro ν
      exact (HasFDerivAt.finsetProd fun p hp => ((he p hp) ν).hasFDerivAt).differentiableAt
    exact hprod.differentiableOn.mul hhd
  · rintro ν ⟨hνS, hνD⟩ hanal
    have hkey : ∀ p ∈ Finset.univ.filter
        (fun p : Fin r × Fin r => p.1 < p.2 ∧ w p.2 < w p.1),
        AnalyticAt ℂ (Λ' p.1 p.2) (1 - (n : ℂ) * (ν p.1 - ν p.2)) ∧
          Λ' p.1 p.2 (1 - (n : ℂ) * (ν p.1 - ν p.2)) =
            e p.1 p.2 ((n : ℂ) * (ν p.1 - ν p.2)) * Λ p.1 p.2 ((n : ℂ) * (ν p.1 - ν p.2)) := by
      intro p hp
      have hlt := (Finset.mem_filter.mp hp).2.1
      refine (hΛ' p.1 p.2 hlt).2.2 _ ?_ (hanal p hp).1
      have hs := hνS p.1 p.2 hlt
      have hre : ((n : ℂ) * (ν p.1 - ν p.2)).re = (n : ℝ) * ((ν p.1).re - (ν p.2).re) := by
        simp [Complex.mul_re]
      rw [hre]
      nlinarith
    rw [hheq ν hνD hνS fun p hp => ⟨(hanal p hp).2, (hkey p hp).1⟩,
      Finset.prod_congr rfl fun p hp => (hkey p hp).2, Finset.prod_mul_distrib]
    ring

end Properties

/-- `KPNormalizedIntertwiningCoefficientStatement` implies
`KPNormalizedIntertwiningHolomorphyStatement`. -/
theorem kpNormalizedIntertwiningHolomorphyStatement_of_coefficientStatement
    (h : KPNormalizedIntertwiningCoefficientStatement.{u}) :
    KPNormalizedIntertwiningHolomorphyStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpNormalizedIntertwiningHolomorphyProperties_of_coefficientProperties _ _ _ _ _ _ _ _
    (h K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

/-- Holomorphy of the L-normalized intertwining integrals for sections finite under the
archimedean compact subgroup. The coefficient factorization applies to the underlying section. -/
theorem kpNormalizedIntertwiningHolomorphyKFinite :
    KPNormalizedIntertwiningHolomorphyKFiniteStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
    μ hμ ω l hω hl χ hχ Λ hΛ S w f hf
  exact kpNormalizedIntertwiningHolomorphyStatement_of_coefficientStatement
    kpNormalizedIntertwiningCoefficient K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
    μ hμ ω l hω hl χ hχ Λ hΛ w f hf.1

end Langlands.KazhdanPatterson
