import Langlands.Covering.KazhdanPatterson.KPEisensteinLimitEquivarianceStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalNormalizingFactor
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelSmallRank
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic

/-!
# The residues at an exceptional point from a holomorphic normalization

Let `ω` be exceptional and let `C` be the holomorphic extension at `0` of the normalizing factor
`(∏_{i<j} Λ i j (n(ν i - ν j)))⁻¹`. Suppose that for every section `f` the normalized series
`C ν · Eis ν f` agrees, on a neighbourhood `W` of `0` intersected with `U`, with a family `H ν`
holomorphic in `ν` on `W` whose values are smooth metaplectic forms. This module shows that the
residue properties of Kazhdan and Patterson (§II.1, p. 113) then hold at `ω`, given the
equivariance of normalized limits (`KPEisensteinLimitEquivarianceProperties`).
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

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ}

/-- A function holomorphic on a neighbourhood of `0` in `ℂʳ` is analytic at `0`. -/
private theorem analyticAt_zero_of_differentiableOn {H : (Fin r → ℂ) → ℂ}
    {W : Set (Fin r → ℂ)} (hW : W ∈ 𝓝 (0 : Fin r → ℂ)) (hd : DifferentiableOn ℂ H W) :
    AnalyticAt ℂ H 0 := by
  obtain ⟨V, hVW, hVo, h0V⟩ := mem_nhds_iff.mp hW
  exact Langlands.Analysis.SeveralComplex.analyticAt_of_differentiableOn hVo (hd.mono hVW) h0V

/-- The residue properties at an exceptional `ω` follow from a holomorphic normalization of the
continued Eisenstein series near `0` with smooth metaplectic values, and the equivariance of
normalized limits. The hypothesis `hHol` is asked for every `C` holomorphic at `0` that agrees near
`0` with the normalizing factor wherever every factor is analytic. -/
theorem kpExceptionalResidue_of_holomorphicNormalization
    (hE : KPEisensteinLimitEquivarianceProperties D c hOpen hπ hA σ hσ ε)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hex : IsKPAdelicExceptionalCharacter D c ω)
    {χ : Fin r → Fin r → HeckeCharacter K}
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    {Λ : Fin r → Fin r → ℂ → ℂ}
    (hΛc : ∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    {Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    {U : Set (Fin r → ℂ)}
    (hEis : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmer : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (hHol : ∀ C : (Fin r → ℂ) → ℂ, AnalyticAt ℂ C 0 →
      (∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
        (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))) →
        C ν = (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∃ W ∈ 𝓝 (0 : Fin r → ℂ), ∃ H : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          (∀ g : D.cocycle.Extension, DifferentiableOn ℂ (fun ν => H ν g) W) ∧
          (∀ g : D.cocycle.Extension, ∀ ν ∈ W ∩ U, C ν * Eis ν f g = H ν g) ∧
          ∀ ν ∈ W, IsKPSmoothMetaplecticForm D σ ε (H ν)) :
    (∃ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
      IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ) ∧
      ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
        IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
          IsKPSmoothMetaplecticForm D σ ε (θ f) ∧
          ∀ h : D.cocycle.Extension,
            θ (Whittaker.rightTranslation ℂ D.cocycle.Extension h f) =
              Whittaker.rightTranslation ℂ D.cocycle.Extension h (θ f) := by
  obtain ⟨C, hCa, hC⟩ := hex.exists_analyticAt_normalizingFactor hl hχ hΛc
  have hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ :=
    fun i j hij => (hΛc i j hij).1
  have hUd : Dense U := (hmer 0 (Submodule.zero_mem _) 1).2.1
  have hN := hHol C hCa hC
  have hpt : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      ∃ H : (Fin r → ℂ) → ℂ, AnalyticAt ℂ H 0 ∧
        ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ν ∈ U → C ν * Eis ν f g = H ν := by
    intro f hf g
    obtain ⟨W, hW, H, hd, heq, -⟩ := hN f hf
    refine ⟨fun ν => H ν g, analyticAt_zero_of_differentiableOn hW (hd g), ?_⟩
    filter_upwards [hW] with ν hν hνU using heq g ν ⟨hν, hνU⟩
  refine ⟨exists_isKPExceptionalResidue_of_eventually_eq hC fun f hf g => ?_,
    fun θ hθ f hf => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨H, hHa, hHe⟩ := hpt f hf g
    exact ⟨H, hHa.continuousAt, hHe⟩
  · obtain ⟨W, hW, H, hd, heq, hsm⟩ := hN f hf
    have hθf : θ f = H 0 := by
      funext g
      refine hθ.eq_of_eventually_eq hΛ hUd hC hf
        (analyticAt_zero_of_differentiableOn hW (hd g)).continuousAt ?_
      filter_upwards [hW] with ν hν hνU using heq g ν ⟨hν, hνU⟩
    rw [hθf]
    exact hsm 0 (mem_of_mem_nhds hW)
  · exact IsKPExceptionalResidue.rightTranslation_eq_of_limitEquivariance hE hω hl hex hΛ hEis hmer
      hCa hC hpt hθ hf (rightTranslation_mem_kpEisensteinSections _ _ _ _ _ _ _ hf h)

end Langlands.KazhdanPatterson
