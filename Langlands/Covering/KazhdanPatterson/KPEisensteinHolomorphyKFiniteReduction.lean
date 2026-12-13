import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermHolomorphyKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleKFiniteStatement

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Properties

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- For a cover with finite coefficients, normalized holomorphy on compact-finite sections
follows from the constant term principle, normalized constant term holomorphy and the
existence of the root Hecke characters. -/
theorem kpEisensteinHolomorphyKFiniteProperties_of_normalizedConstantTerm
    (hCT : KPEisensteinConstantTermPrincipleKFiniteStatement.{u, w})
    (hN : KPNormalizedConstantTermHolomorphyKFiniteProperties D c hOpen hπ hA σ hσ ε)
    (hχ : ∀ ω : kpPowerCenterPreimage D c →* ℂˣ, IsKPEisensteinCharacter D c σ ε ω →
      ∀ i j : Fin r, i < j → ∃ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω i j χ) :
    KPEisensteinHolomorphyKFiniteProperties D c hOpen hπ hA σ hσ ε := by
  classical
  intro ω l hω hl
  refine ⟨hχ ω hω, ?_⟩
  intro χ hχω Λ hΛ S Eis U hEis hmer f hf g ν₀ hν₀ hT
  obtain ⟨a, q, ha, hq, hqfreq, haq, hqne, hqev⟩ :=
    exists_analyticAt_eq_mul_prod_of_meromorphicAt
      (Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)) (fun p => Λ p.1 p.2)
      (fun p ν => 1 + n * (ν p.1 - ν p.2)) ν₀
      (fun p hp => (hΛ p.1 p.2 (Finset.mem_filter.mp hp).2).1 _ (Set.mem_univ _))
      (fun p _ => by
        have h₁ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) p.1).analyticAt ν₀
        have h₂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) p.2).analyticAt ν₀
        exact analyticAt_const.add (analyticAt_const.mul (h₁.sub h₂)))
      (frequently_rootValue_ne ν₀)
  have hdiv : ∀ ν, q ν ≠ 0 → a ν / q ν =
      ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)) := by
    intro ν hν
    rw [haq ν, mul_div_cancel_left₀ _ hν]
  obtain ⟨W₁, hW₁, hN'⟩ := hN ω l hω hl χ hχω Λ hΛ Eis U hEis hmer f hf ν₀ hν₀ hT
  have hyp : (letI := D.adelicTopology
      ∃ W ∈ 𝓝 ν₀, ∀ g : D.cocycle.Extension, ∃ h : (Fin r → ℂ) → ℂ,
        DifferentiableOn ℂ h W ∧ ∀ ν ∈ W ∩ U, q ν ≠ 0 →
          a ν / q ν * borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
            (Eis ν f) g = h ν) := by
    obtain ⟨W₂, hW₂, hW₂'⟩ := hqev.exists_mem
    refine ⟨W₁ ∩ W₂, Filter.inter_mem hW₁ hW₂, fun g' => ?_⟩
    obtain ⟨h, hh, hh'⟩ := hN' g'
    refine ⟨h, hh.mono Set.inter_subset_left, fun ν hν hqν => ?_⟩
    rw [hdiv ν hqν]
    exact hh' ν ⟨hν.1.1, hν.2⟩ fun i j hij =>
      hW₂' ν hν.1.2 hqν (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  obtain ⟨W, hW, H, hH, hHeq, -⟩ :=
    hCT K n r A D c hOpen hπ hA σ hσ ε ω l hω hl Eis U hEis hmer ν₀ a q ha hq hqfreq f hf hyp
  refine ⟨W, hW, fun ν => H ν g, hH g, fun ν hν hanalytic => ?_⟩
  have hqν : q ν ≠ 0 := hqne ν fun p hp => hanalytic p.1 p.2 (Finset.mem_filter.mp hp).2
  have := hHeq g ν hν hqν
  rwa [hdiv ν hqν] at this

end Properties

/-- The compact-finite form of the holomorphy assertion of Theorem II.1.3 of Kazhdan and Patterson
(`KPEisensteinHolomorphyKFiniteStatement`) follows from the holomorphy of the normalized constant term
(`KPNormalizedConstantTermHolomorphyKFiniteStatement`) and the principle of the constant term
(`KPEisensteinConstantTermPrincipleKFiniteStatement`). The root characters are Hecke characters by
`kpWeil_exists_isKPRootPowerHeckeCharacter`, and `AdeleQuotient K` is compact by
`compactSpace_adeleQuotient`. -/
theorem kpEisensteinHolomorphyKFiniteStatement_of_normalizedConstantTerm
    (hN : KPNormalizedConstantTermHolomorphyKFiniteStatement.{u})
    (hCT : KPEisensteinConstantTermPrincipleKFiniteStatement.{u, u}) :
    KPEisensteinHolomorphyKFiniteStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  exact kpEisensteinHolomorphyKFiniteProperties_of_normalizedConstantTerm _ c hOpen hπ _ _ _ ε hCT
    (hN K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (fun ω hω i j hij => kpWeil_exists_isKPRootPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff
      hOpen hπ (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε ω hω hij.ne)

/-- Reduction on compact-finite sections, with coefficient groups for the principle
in the universe of the number field. -/
def KPEisensteinHolomorphyKFiniteFromInputs : Prop :=
  KPNormalizedConstantTermHolomorphyKFiniteStatement.{u} →
  KPEisensteinConstantTermPrincipleKFiniteStatement.{u, u} →
  KPEisensteinHolomorphyKFiniteStatement.{u}

theorem kpEisensteinHolomorphyKFiniteFromInputs : KPEisensteinHolomorphyKFiniteFromInputs.{u} :=
  fun hN hCT => kpEisensteinHolomorphyKFiniteStatement_of_normalizedConstantTerm hN hCT

end Langlands.KazhdanPatterson

