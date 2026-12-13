import Langlands.Covering.KazhdanPatterson.KPTranslatedWhittakerCrossRatio
import Langlands.Covering.KazhdanPatterson.KPTranslatedWhittakerLimit
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerCrossContinuation

/-! # Cross multiplication for the translated exceptional coefficients -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Filter Set NumberField Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Covering.CentralCover
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

variable (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ) {ε : A →* ℂˣ} {l : Fin r → ℝ}

local notation "S" => kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω

local notation "Place" => NumberField.InfinitePlace K

/-- The cross multiplication identity for two sections with the same finite part,
allowing different tuples of complex arguments. -/
def HasKPTranslatedResidueComparison [CompactSpace (AdeleQuotient K)]
    (θ : (E → ℂ) → E → ℂ) (ψ : AddChar (Adeles K) Circle)
    (b : Place → ℂˣ) (j : KPComplexPlaceLiftFamily D) : Prop :=
  letI := D.adelicTopology
  let W := borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
  ∀ (f f' : E → ℂ), f ∈ S → f' ∈ S →
  ∀ (G : kpFiniteAdelicCover D → ℂ) (k : Place → Fin r → ℤ)
    (Fl Fl' : Place → (Fin r → ℂ) → GeneralLinear r ℂ → ℂ),
    (∀ v, IsKPComplexFlatFamily (k v) (Fl v)) →
    (∀ v, IsKPComplexFlatFamily (k v) (Fl' v)) → ∀ s : Place → Fin r → ℂ,
    IsKPComplexSectionFactorization D j f G (fun v => Fl v (s v)) →
    IsKPComplexSectionFactorization D j f' G (fun v => Fl' v (s v)) →
    ∀ (t t' : Place → GeneralLinear r ℂ) (C C' : Place → (Fin r → ℂ) → ℂ),
    (∀ v, Differentiable ℂ (C v)) → (∀ v, Differentiable ℂ (C' v)) →
    (∀ v, ∀ z ∈ kpComplexDominantRegion r, C v z = kpScaledIntegral (b v) (t v) (Fl v z)) →
    (∀ v, ∀ z ∈ kpComplexDominantRegion r, C' v z = kpScaledIntegral (b v) (t' v) (Fl' v z)) →
    ∀ g : kpFiniteAdelicCover D,
      W (θ f) (g.val * kpAdelicComplexLift D j t) * ∏ v, C' v (s v) =
      W (θ f') (g.val * kpAdelicComplexLift D j t') * ∏ v, C v (s v)


set_option maxHeartbeats 1300000 in
theorem kpTranslatedResidueComparison [Finite A] [CompactSpace (AdeleQuotient K)]
    (huni : HasKPExceptionalUniformBounds D c hOpen hπ hA σ hσ ε)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hexc : IsKPAdelicExceptionalCharacter D c ω)
    (χ : Fin r → Fin r → HeckeCharacter K)
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (Λ : Fin r → Fin r → ℂ → ℂ) (hΛ : ∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    {j : KPComplexPlaceLiftFamily D}
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    {Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    {U : Set (Fin r → ℂ)}
    (hEis : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmer : ∀ f ∈ S, ∀ x : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f x) U)
    {θ : (E → ℂ) → E → ℂ} (hθ : IsKPExceptionalResidue D S Λ Eis U θ)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ a, ψ a ≠ 1)
    {b : Place → ℂˣ} (hψC : IsKPComplexWhittakerScale ψ b) :
    letI := D.adelicTopology
    (∀ f ∈ S, θ f ∈ continuousRationalInvariantFunctions σ) ∧
      HasKPTranslatedResidueComparison D c hOpen hπ hA σ hσ ω θ ψ b j := by
  let := D.adelicTopology
  have he : {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f} =
      (S : Set (E → ℂ)) :=
    Set.ext fun f => (mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ).symm
  have hlim := translatedWhittakerLimit D c hOpen hπ hA σ hσ ε huni ω l hω hl χ hχ Λ hΛ
  dsimp only at hlim
  rw [he] at hlim
  have hL := hlim Eis U hEis hmer ψ hψ hψK
  refine ⟨fun f hf => (hL f hf hexc θ hθ 1).2.1, ?_⟩
  intro f f' hf hf' G k Fl Fl' hFl hFl' s hfac hfac' t t' C C' hC hC' hCJ hCJ' g
  obtain ⟨hW, _, hT⟩ := hL f hf hexc θ hθ (g.val * kpAdelicComplexLift D j t)
  obtain ⟨hW', _, hT'⟩ := hL f' hf' hexc θ hθ (g.val * kpAdelicComplexLift D j t')
  have hcross : ∀ ν ∈ U,
      (letI := D.adelicTopology;
        borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
          (Eis ν f) (g.val * kpAdelicComplexLift D j t)) * ∏ v, C' v (s v + ν) =
      (letI := D.adelicTopology;
        borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
          (Eis ν f') (g.val * kpAdelicComplexLift D j t')) * ∏ v, C v (s v + ν) := by
    have hE (C : Place → (Fin r → ℂ) → ℂ) (hC : ∀ v, Differentiable ℂ (C v)) :
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν : Fin r → ℂ => ∏ v, C v (s v + ν)) univ :=
      isMeromorphicOn_of_eqOn_div (g := fun _ => 1) isOpen_univ dense_univ
        (differentiable_const 1) (differentiable_prod_comp_add hC s)
        (fun _ _ => one_ne_zero) (fun _ _ => (div_one _).symm)
    have hm₁ := hW.mul (hE C' hC')
    have hm₂ := hW'.mul (hE C hC)
    rw [inter_univ] at hm₁ hm₂
    obtain ⟨ν₀, hν₀, hν₀s⟩ := exists_mem_kpEisensteinConvergenceSet_add_mem_kpComplexDominantRegion l s
    intro ν hν
    refine hm₁.eq_of_eqOn_isOpen hm₂ (isOpen_kpEisensteinConvergenceSet_inter_dominant l s)
      ⟨ν₀, hν₀, hν₀s⟩ (fun μ hμ _ _ => ?_) ν hν hν
    obtain ⟨hμc, hμs⟩ := hμ
    have hF := isFlatBorelFamily_flatBorelFamily (kpNumberFieldAdelicProjection D) f
    have hF' := isFlatBorelFamily_flatBorelFamily (kpNumberFieldAdelicProjection D) f'
    have hGCR := kpTranslatedWhittakerCrossRatio c hOpen hπ hA σ hσ hω hl hsec
      hf.1 hf'.1 hFl hFl' s hfac hfac' hF hF' hμc ψ hψ hψK hψ1 hψC g t t'
    have h1 : ∏ v, C' v (s v + μ) = ∏ v, kpScaledIntegral (b v) (t' v) (Fl' v (s v + μ)) :=
      Finset.prod_congr rfl fun v _ => hCJ' v _ (hμs v)
    have h2 : ∏ v, C v (s v + μ) = ∏ v, kpScaledIntegral (b v) (t v) (Fl v (s v + μ)) :=
      Finset.prod_congr rfl fun v _ => hCJ v _ (hμs v)
    simp only [Pi.mul_apply]
    rw [hEis μ hμc f hf _ hF, hEis μ hμc f' hf' _ hF', h1, h2]
    exact hGCR
  have hne := neBot_nhdsWithin_kpExceptionalResidueDomain n
    (Λ := Λ) (fun i j hij => (hΛ i j hij).1) (hmer f hf 1).2.1
  have hc (B : Place → (Fin r → ℂ) → ℂ) (hB : ∀ v, Differentiable ℂ (B v)) :
      Tendsto (fun ν : Fin r → ℂ => ∏ v, B v (s v + ν)) (𝓝 0) (𝓝 (∏ v, B v (s v))) := by
    simpa only [add_zero] using (differentiable_prod_comp_add hB s).continuous.tendsto 0
  refine tendsto_nhds_unique_of_eventuallyEq
    (hT.mul ((hc C' hC').mono_left nhdsWithin_le_nhds))
    (hT'.mul ((hc C hC).mono_left nhdsWithin_le_nhds)) ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  simp only [mul_assoc]
  exact congrArg (_ * ·) (hcross ν hν.1)

end Langlands.KazhdanPatterson
