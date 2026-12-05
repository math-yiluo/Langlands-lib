import Langlands.Covering.KazhdanPatterson.KPEisensteinSeries
import Langlands.Covering.GenuineBorelConstantTerm

/-!
# The constant term of the Kazhdan–Patterson Eisenstein series

For a finite central extension of `GL_r(𝔸_K)` assembled from local central extensions, trivial on
the tame integral levels, with a lift `σ` of the rational points, this module states the formula
of Kazhdan and Patterson (Proposition II.1.2) for the constant term along the Borel subgroup of
the Eisenstein series `E(g, ω, f)` of a function `f` in the space `𝓕₀(ω)` of
`kpEisensteinSections`, in the range of absolute convergence:

`∫_{N(K) \ N(𝔸_K)} E(n g, ω, f) dn = ∑_{w} ∫_{N_w(𝔸_K)} f(σ(P_w)⁻¹ ñ g) dn`,

the sum over the permutations `w` of `{0, …, r - 1}`, with `N_w = N ∩ P_w N⁻ P_w⁻¹`, the Haar
probability measure on `N(K) \ N(𝔸_K)` and the Haar measure on `N_w(𝔸_K)` that is the product of
copies of the Haar measure on `𝔸_K` giving `𝔸_K / K` volume one. Each integral on the right
converges absolutely.

The statement is not proved here.
-/

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

/-- The constant term of the Eisenstein series of Kazhdan and Patterson along the Borel subgroup
(Proposition II.1.2): for a finite coefficient group, a quasicharacter `ω` of `H̃_{n,𝔸} Z̃_𝔸`
extending `ε` with real exponent `λ` such that `λ - ρ` lies in the open dominant Weyl chamber,
an additive Haar measure `μ` on `𝔸_K` with `meas(𝔸_K / K) = 1`, `f ∈ 𝓕₀(ω)` and `g` in the
cover, the intertwining integrands `n ↦ f(σ(P_w)⁻¹ ñ g)` on `N_w(𝔸_K)` are integrable for the
product of copies of `μ`, and the constant term `borelConstantTerm` of
`E(·, ω, f) = kpEisensteinSeries D σ f` at `g` is `∑_w I_w f(g)`, with
`I_w f(g) = borelIntertwiningIntegral`. The unipotent lifts are those of
`kpNumberFieldUnipotentLiftFamily`. -/
def KPEisensteinConstantTermStatement : Prop :=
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
    (ε : A →* ℂˣ) (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ)
    (μ : @Measure (Adeles K) (borel (Adeles K))),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      IsKPEisensteinDominant l → IsCovolumeOneAdeleHaar μ →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        letI := D.adelicTopology
        letI : MeasurableSpace (Adeles K) := borel _
        (∀ w : Equiv.Perm (Fin r),
            Integrable
              (borelIntertwiningIntegrand (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                w f g)
              (Measure.pi fun _ => μ)) ∧
          borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
              (kpEisensteinSeries D σ f) g =
            ∑ w : Equiv.Perm (Fin r),
              borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                μ w f g

end Langlands.KazhdanPatterson
