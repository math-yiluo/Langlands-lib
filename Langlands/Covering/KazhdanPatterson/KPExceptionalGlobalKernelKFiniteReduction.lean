import Langlands.Covering.GenuineBorelRightTranslation
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwiningLimitKFinite
import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermIdentityKFinite
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueJetExpansion
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueConstantTermDetection
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleKFiniteStatement

/-!
# The exceptional kernel comparison from compact-finite analytic inputs

The same set of sections is used throughout. The long operator inherits equivariance by applying
the constant term identity at the two given sections. The converse kernel inclusion uses an
expansion in jets of a regularization of the family through a single section.
-/

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Cover

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ}
  [NeZero n] {r : ℕ} {A : Type w} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The compact-finite comparison on a cover with finite coefficient group, from uniform
holomorphy, the continued constant term, holomorphy of normalized intertwining integrals,
the residue properties, local regularization and detection for finite sums of jets. -/
def KPExceptionalGlobalKernelKFiniteReduction : Prop :=
  KPEisensteinUniformHolomorphyKFiniteProperties D c hOpen hπ hA σ hσ ε →
  KPContinuedConstantTermKFiniteProperties D c hOpen hπ hA σ hσ ε →
  KPNormalizedIntertwiningHolomorphyKFiniteProperties D c hOpen hπ hA σ hσ ε →
  KPExceptionalResidueKFiniteProperties D c hOpen hπ hA σ hσ ε →
  KPEisensteinLocalRegularizationKFiniteStatement.{u, w} →
  KPEisensteinConstantTermDetectionKFiniteStatement.{u, w} →
  IsCovolumeOneAdeleHaar μ →
  KPExceptionalGlobalKernelKFiniteProperties D c hOpen hπ hA σ hσ ε μ

theorem kpExceptionalGlobalKernelKFiniteReduction :
    KPExceptionalGlobalKernelKFiniteReduction D c hOpen hπ hA σ hσ ε μ := by
  intro huni hcont hNIH hRes hReg hDet hμ ω l S hEisC hl hω χ hχ Λ hΛ Eis Iw U hdom hmer
  have hdomE : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν) :=
    fun ν hν f hf F hF => (hdom ν hν f hf F hF).1
  have hdomI : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
          IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
          letI := D.adelicTopology
          borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
              Fin.revPerm (F ν) g =
            borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g :=
    fun ν hν f hf F hF => (hdom ν hν f hf F hF).2
  have hmerE : ∀ f ∈ S, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U :=
    fun f hf g => (hmer f hf g).1
  have hmerI : ∀ f ∈ S, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) U :=
    fun f hf g => (hmer f hf g).2
  refine ⟨kpExceptionalLongIntertwiningLimitKFinite D c hOpen hπ hA σ hσ ε μ hNIH hμ ω l hEisC hl hω
    χ hχ Λ hΛ Iw U hdomI hmerI, ?_⟩
  intro θ Ĩ hθ hĨ f hf
  have hct : ∀ f ∈ S,
      (letI := D.adelicTopology
       borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (θ f)) = Ĩ f :=
    fun f hf => kpExceptionalConstantTermIdentityKFinite D c hOpen hπ hA σ hσ ε μ huni hcont hNIH hμ ω l
      hEisC hl hω χ hχ Λ hΛ Eis Iw U hdom hmer θ Ĩ hθ hĨ f hf
  let := D.adelicTopology
  have hTG := D.adelic_isTopologicalGroup hOpen
  refine ⟨hct f hf, ?_, ?_, ?_⟩
  · intro h htranslate
    have hR := ((hRes ω l hEisC hl hω χ hχ Λ hΛ Eis U hdomE hmerE).2 θ hθ f hf).2 h htranslate
    rw [← hct _ htranslate, hR, borelConstantTerm_rightTranslation, hct f hf]
  · intro hzero
    rw [← hct f hf, hzero, borelConstantTerm_zero]
  · intro hzero
    obtain ⟨W, hWo, h0W, d, hd, hdne, G, hGd, hGE, hGsm, -, -⟩ :=
      hReg K n r A D c hOpen hπ hA σ hσ ε ω l hEisC hl Eis U hdomE hmerE f hf 0
    obtain ⟨-, -, -, -, he⟩ := huni ω l hEisC hl χ hχ Λ hΛ Eis U hdomE hmerE f hf
    obtain ⟨e, N, b, hb⟩ := kpExceptionalResidueJetExpansion D c ω l hl hω χ hχ Λ hΛ S Eis U θ
      (hmerE f hf 1).1 (hmerE f hf 1).2.1 hθ f hf (he hω θ hθ) W d G (hWo.mem_nhds h0W)
      hd hdne hGd hGE
    obtain ⟨Lb, hLc, hLb, hLrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ hA σ hσ
    have hsm := hGsm 0 h0W e
    have hsum : ∀ g, ∑ i ∈ Finset.range N, b i *
        borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
          (lineJet G 0 e i) g = 0 := by
      intro g
      rw [← borelConstantTerm_sum_mul (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ hμ
        Lb hLc hLb hLrat N b (fun i => lineJet G 0 e i) (fun i => (hsm i).1)
        (fun i a x => by rw [hLrat]; exact (hsm i).2.2.1 a.val x) g]
      have hsumθ : (fun x => ∑ i ∈ Finset.range N, b i * lineJet G 0 e i x) = θ f :=
        (funext hb).symm
      rw [hsumθ, hct f hf, hzero]
      rfl
    have hvan := hDet K n r A D c hOpen hπ hA σ hσ ε ω l hEisC hl Eis U hdomE hmerE f hf
      W d G hWo hd hGd hGE hGsm 0 h0W e N b hsum
    exact funext fun g => (hb g).trans (hvan g)

end Cover

/-- The six compact-finite inputs imply the comparison for the Hilbert-symbol cover. -/
def KPExceptionalGlobalKernelKFiniteFromInputs : Prop :=
  KPEisensteinUniformHolomorphyKFiniteStatement.{u} →
  KPContinuedConstantTermKFiniteStatement.{u} →
  KPNormalizedIntertwiningHolomorphyKFiniteStatement.{u} →
  KPExceptionalResidueKFiniteStatement.{u} →
  KPEisensteinLocalRegularizationKFiniteStatement.{u, u} →
  KPEisensteinConstantTermDetectionKFiniteStatement.{u, u} →
  KPExceptionalGlobalKernelKFiniteStatement.{u}

theorem kpExceptionalGlobalKernelKFiniteFromInputs : KPExceptionalGlobalKernelKFiniteFromInputs.{u} := by
  intro hUH hCCT hNIH hRes hReg hDet K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ
    ε μ hε hμ
  exact kpExceptionalGlobalKernelKFiniteReduction _ c hOpen hπ _ _ _ ε μ
    (hUH K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hCCT K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hNIH K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hRes K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε) hReg hDet hμ

end Langlands.KazhdanPatterson
