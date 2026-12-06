import Langlands.Covering.KazhdanPatterson.KPEisensteinSeries
import Langlands.Covering.KazhdanPatterson.KPMetaplecticForms
import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Covering.GenuineEisensteinContinuation
import Langlands.Analysis.Meromorphic.AnalyticSystems

/-!
# The principle of the constant term for the Kazhdan–Patterson Eisenstein series

For a finite central extension of `GL_r(𝔸_K)` assembled from local central extensions, trivial on
the tame integral levels, with a lift `σ` of the rational points, this module states the principle
of the constant term for the meromorphically continued Eisenstein series `E(g, ω|·|^ν, f_ν)` of a
flat family of sections: if, near a point `ν₀`, a meromorphic scalar `a(ν) / q(ν)` times the
constant term along the Borel subgroup is holomorphic, then `a(ν) / q(ν) · E(g, ω|·|^ν, f_ν)` is
holomorphic near `ν₀`, and its values, at `ν₀` included, are smooth metaplectic forms.

The statement is not proved here. See the paired Markdown.
-/

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold Topology

attribute [local instance] trivialCoefficientAction

universe u w

/-- The principle of the constant term for the continued Eisenstein series of Kazhdan and
Patterson. Let `ω` be a quasicharacter of `H̃_{n,𝔸} Z̃_𝔸` extending `ε` with real exponent `λ`, and
let `Eis ν f` and the open set `U` satisfy the defining properties of the continued Eisenstein
series: where `λ + Re ν - ρ` lies in the open dominant Weyl chamber, `Eis ν f` is the Eisenstein
series `kpEisensteinSeries D σ (F ν)` of the flat family `F` through `f ∈ 𝓕₀(ω)`, and for every
`f ∈ 𝓕₀(ω)` and every `g` the function `ν ↦ Eis ν f g` is meromorphic with domain of holomorphy
`U`. Let `ν₀` be any point, `a` and `q` scalar functions analytic at `ν₀` with `q` not identically
zero near `ν₀`, and `f ∈ 𝓕₀(ω)`. Suppose that there is a neighbourhood `W` of `ν₀` such that for
every `g` the function `ν ↦ a ν / q ν · (borelConstantTerm (Eis ν f)) g` agrees, at the points of
`W ∩ U` where `q` does not vanish, with a function holomorphic on `W`. Then there are a
neighbourhood `W` of `ν₀` and a function `H` such that `ν ↦ H ν g` is holomorphic on `W` for every
`g`, `a ν / q ν · Eis ν f g = H ν g` at the points `ν ∈ W ∩ U` with `q ν ≠ 0`, and every `H ν`,
`ν ∈ W`, is a smooth metaplectic form. For `q = 1` this is the principle for a holomorphic scalar
`a`. The unipotent lifts are those of `kpNumberFieldUnipotentLiftFamily`. -/
def KPEisensteinConstantTermPrincipleStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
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
      ∀ (ν₀ : Fin r → ℂ) (a q : (Fin r → ℂ) → ℂ), AnalyticAt ℂ a ν₀ → AnalyticAt ℂ q ν₀ →
      (∃ᶠ ν in 𝓝 ν₀, q ν ≠ 0) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        (letI := D.adelicTopology
          ∃ W ∈ 𝓝 ν₀, ∀ g : D.cocycle.Extension, ∃ h : (Fin r → ℂ) → ℂ,
            DifferentiableOn ℂ h W ∧ ∀ ν ∈ W ∩ U, q ν ≠ 0 →
              a ν / q ν * borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                (Eis ν f) g = h ν) →
        ∃ W ∈ 𝓝 ν₀, ∃ H : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          (∀ g : D.cocycle.Extension, DifferentiableOn ℂ (fun ν => H ν g) W) ∧
          (∀ g : D.cocycle.Extension, ∀ ν ∈ W ∩ U, q ν ≠ 0 → a ν / q ν * Eis ν f g = H ν g) ∧
          ∀ ν ∈ W, IsKPSmoothMetaplecticForm D σ ε (H ν)

end Langlands.KazhdanPatterson
