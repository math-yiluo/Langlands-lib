import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwiningLimit
import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermIdentity
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueConstantTermDetection
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueEquivariance
import Langlands.Covering.KazhdanPatterson.KPEisensteinLimitEquivarianceStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermStatement
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelStatement

/-!
# The global step of Theorem II.2.1 of Kazhdan and Patterson, from analytic inputs

This module derives `KPExceptionalGlobalKernelStatement` (Kazhdan and Patterson, *Metaplectic
forms*, §II.1, p. 114, and §II.2, p. 118) from seven Library statements about the continued
Eisenstein series and intertwining integrals.

* `KPExceptionalGlobalKernelReduction`, proved by `kpExceptionalGlobalKernelReduction`: on the
  cover given by a restricted-product cocycle with finite coefficient group, the uniform
  holomorphy of the normalized Eisenstein series, the continued constant term formula, the
  holomorphy of the L-normalized intertwining integrals, the holomorphy of the normalized constant
  term, the equivariance of normalized limits, the local regularization of the continued series
  and the detection by the constant term give `KPExceptionalGlobalKernelProperties` for every
  covolume-one Haar measure on `𝔸_K`.
* `KPExceptionalGlobalKernelFromInputs`, proved by `kpExceptionalGlobalKernelFromInputs`: the
  corresponding global statements give `KPExceptionalGlobalKernelStatement`.

The four assertions of `KPExceptionalGlobalKernelProperties` come from
`kpExceptionalLongIntertwiningLimit` (existence of `Ĩ`), `kpExceptionalConstantTermIdentity`
(the constant term of `θ f` is `Ĩ f`), `kpExceptionalLongResidueEquivariance` (equivariance of
`Ĩ`, and `θ f = 0 → Ĩ f = 0`) with `kpEisensteinConstantTermPrinciple_of_inputs`, and
`kpExceptionalResidueConstantTermDetection` (`Ĩ f = 0 → θ f = 0`).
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

/-- The global step of Theorem II.2.1 of Kazhdan and Patterson on the cover given by `D` (with a
finite coefficient group `A`), the lift `σ` of the rational points and the measure `μ`, from
analytic inputs: the uniform holomorphy of the normalized continued Eisenstein series
(`KPEisensteinUniformHolomorphyProperties`), the continued constant term formula
(`KPContinuedConstantTermProperties`), the holomorphy of the L-normalized intertwining integrals
(`KPNormalizedIntertwiningHolomorphyProperties`), the holomorphy of the normalized constant term at
the exceptional points (`KPExceptionalConstantTermHolomorphyProperties`), the equivariance of
normalized limits (`KPEisensteinLimitEquivarianceProperties`), the local regularization of the
continued series (`KPEisensteinLocalRegularizationStatement`) and its detection by the Borel
constant term (`KPEisensteinConstantTermDetectionStatement`), together with
`meas(𝔸_K / K) = 1` for `μ`, imply `KPExceptionalGlobalKernelProperties`. -/
def KPExceptionalGlobalKernelReduction : Prop :=
  have := ‹Finite A›
  KPEisensteinUniformHolomorphyProperties D c hOpen hπ hA σ hσ ε →
  KPContinuedConstantTermProperties D c hOpen hπ hA σ hσ ε →
  KPNormalizedIntertwiningHolomorphyProperties D c hOpen hπ hA σ hσ ε →
  KPExceptionalConstantTermHolomorphyProperties D c hOpen hπ hA σ hσ ε →
  KPEisensteinLimitEquivarianceProperties D c hOpen hπ hA σ hσ ε →
  KPEisensteinLocalRegularizationStatement.{u, w} →
  KPEisensteinConstantTermDetectionStatement.{u, w} →
  IsCovolumeOneAdeleHaar μ →
  KPExceptionalGlobalKernelProperties D c hOpen hπ hA σ hσ ε μ

theorem kpExceptionalGlobalKernelReduction :
    KPExceptionalGlobalKernelReduction D c hOpen hπ hA σ hσ ε μ := by
  intro huni hcont hNIH hCTH hLE hReg hDet hμ ω l hEisC hl hω χ hχ Λ hΛ Eis Iw U hdom hmer
  have hdomE : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν) :=
    fun ν hν f hf F hF => (hdom ν hν f hf F hF).1
  have hdomI : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
          IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
          letI := D.adelicTopology
          borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
              Fin.revPerm (F ν) g =
            borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g :=
    fun ν hν f hf F hF => (hdom ν hν f hf F hF).2
  have hmerE : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U :=
    fun f hf g => (hmer f hf g).1
  have hmerI : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) U :=
    fun f hf g => (hmer f hf g).2
  refine ⟨kpExceptionalLongIntertwiningLimit D c hOpen hπ hA σ hσ ε μ hNIH hμ ω l hEisC hl hω
    χ hχ Λ hΛ Iw U hdomI hmerI, ?_⟩
  intro θ Ĩ hθ hĨ f hf
  have hct : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      (letI := D.adelicTopology
       borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (θ f)) = Ĩ f :=
    fun f hf => kpExceptionalConstantTermIdentity D c hOpen hπ hA σ hσ ε μ huni hcont hNIH hμ ω l
      hEisC hl hω χ hχ Λ hΛ Eis Iw U hdom hmer θ Ĩ hθ hĨ f hf
  obtain ⟨hR, hker⟩ := kpExceptionalLongResidueEquivariance D c hOpen hπ hA σ hσ ε inferInstance
    (kpEisensteinConstantTermPrinciple_of_inputs hReg hDet) hCTH hLE ω l hEisC hl hω χ hχ Λ hΛ
    Eis U hdomE hmerE θ Ĩ hθ hct f hf
  refine ⟨hct f hf, hR, hker, fun h0 => ?_⟩
  refine kpExceptionalResidueConstantTermDetection D c hOpen hπ hA σ hσ ε hCTH hReg hDet ω l hEisC
    hl hω χ hχ Λ hΛ Eis U hdomE hmerE θ hθ f hf ?_
  rw [hct f hf, h0]

end Cover

/-- The global step of Theorem II.2.1 of Kazhdan and Patterson (`KPExceptionalGlobalKernelStatement`)
follows from the global statements `KPEisensteinUniformHolomorphyStatement`,
`KPContinuedConstantTermStatement`, `KPNormalizedIntertwiningHolomorphyStatement`,
`KPExceptionalConstantTermHolomorphyStatement`, `KPEisensteinLimitEquivarianceStatement`,
`KPEisensteinLocalRegularizationStatement` and `KPEisensteinConstantTermDetectionStatement`. -/
def KPExceptionalGlobalKernelFromInputs : Prop :=
  KPEisensteinUniformHolomorphyStatement.{u} →
  KPContinuedConstantTermStatement.{u} →
  KPNormalizedIntertwiningHolomorphyStatement.{u} →
  KPExceptionalConstantTermHolomorphyStatement.{u} →
  KPEisensteinLimitEquivarianceStatement.{u} →
  KPEisensteinLocalRegularizationStatement.{u, u} →
  KPEisensteinConstantTermDetectionStatement.{u, u} →
  KPExceptionalGlobalKernelStatement.{u}

theorem kpExceptionalGlobalKernelFromInputs : KPExceptionalGlobalKernelFromInputs.{u} := by
  intro hUH hCCT hNIH hCTH hLE hReg hDet K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ
    ε μ hε hμ
  exact kpExceptionalGlobalKernelReduction _ c hOpen hπ _ _ _ ε μ
    (hUH K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hCCT K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hNIH K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hCTH K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hLE K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε) hReg hDet hμ

end Langlands.KazhdanPatterson
