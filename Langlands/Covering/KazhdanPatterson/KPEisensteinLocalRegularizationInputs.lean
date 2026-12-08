import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleReduction
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance
import Langlands.Covering.GenuineBorelFlatFamilies

/-!
# Two inputs for the local regularization of the Kazhdan–Patterson Eisenstein series

For the adelic covers `E → GL_r(𝔸_K)` of `KPEisensteinLocalRegularizationStatement`, with arbitrary
cocycle data `D`, this module states:

* `KPCoverFrechetContinuationStatement`: the continued Eisenstein series of every smooth section
  `f ∈ 𝓕₀(ω)` of finite level is, near every point, meromorphic with values in one Fréchet space
  of functions of uniform moderate growth of a fixed exponent on the cover. Bernstein–Lapid's
  Corollary at the end of §8.6 is the model for the linear group with `K`-finite inducing data;
  the proposition asks for the analogue for all smooth finite-level sections and arbitrary cocycle
  data;
* `KPEisensteinCenterCharacterStatement`: on its domain of holomorphy, the centre of the
  archimedean enveloping algebra acts on the continued Eisenstein series by a character depending
  holomorphically on the parameter.
-/

noncomputable section

universe u w

open Filter Set Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open CategoryTheory AlgebraicGeometry
open scoped Manifold Topology CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

/-- Meromorphic continuation of the Kazhdan–Patterson Eisenstein series in the Fréchet form, for
arbitrary cocycle data. Let `ω` be a quasicharacter of `H̃_{n,𝔸} Z̃_𝔸` as in Kazhdan–Patterson,
with real exponent `λ`, and let `Eis ν f` be a continuation of the Eisenstein series on an open
set `U`, with the defining properties of `KPEisensteinLocalRegularizationStatement`: it is the
series `E(·, ω|·|^ν, f_ν)` of the flat family through `f` when `λ + Re ν - ρ` lies in the open
dominant chamber, and `ν ↦ Eis ν f g` is meromorphic with domain of holomorphy `U` for every `g`.
Then for every `f ∈ 𝓕₀(ω)`, every closed matrix embedding and every smooth atlas of `GL_r`, near
every point `ν ↦ Eis ν f` is a meromorphic function with values in one Fréchet space of right
`L`-invariant functions of uniform moderate growth with exponent `R` on `σ(GL_r(K)) \ E`, for a
finite-level subgroup `L` (`IsKPFrechetMeromorphic`). -/
def KPCoverFrechetContinuationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)
    (ε : A →* ℂˣ) (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        letI := D.adelicTopology
        ∀ {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N)) (hN : 0 < N)
          (hrho : IsClosedSubgroup rho)
          (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
          (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth),
          IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc (kpCoverProjection D)
            (kpCoverRationalLift D σ) (fun ν => Eis ν f) (fun _ => True)

/-- The infinitesimal character of the continued Kazhdan–Patterson Eisenstein series. With `ω`,
`λ` and a continuation `Eis ν f` on `U` as in `KPCoverFrechetContinuationStatement`, every element
`z` of the centre of the archimedean enveloping algebra has an entire function `χ` on `ℂʳ` such
that, for every `f ∈ 𝓕₀(ω)` and every `ν ∈ U`, `z` acts on `Eis ν f` by multiplication by
`χ ν`. -/
def KPEisensteinCenterCharacterStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)
    (ε : A →* ℂˣ) (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
      letI := D.adelicTopology
      ∀ z : ArchimedeanGL.EnvelopingCenter K r, ∃ χ : (Fin r → ℂ) → ℂ, Differentiable ℂ χ ∧
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ ν ∈ U,
          envelopingDerivative (kpNumberFieldAdelicProjection D)
              (ArchimedeanGL.centerInclusion K r z) (Eis ν f) =
            fun g => χ ν * Eis ν f g

end Langlands.KazhdanPatterson
