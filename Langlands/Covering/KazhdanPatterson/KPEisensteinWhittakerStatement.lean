import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement

/-!
# The Whittaker coefficients of the Eisenstein series of Kazhdan and Patterson

This module states the unfolding of the Whittaker coefficient of the Eisenstein series of
Kazhdan and Patterson in the range of absolute convergence (§II.2, p. 120): for `f₀ ∈ 𝓕₀(ω)`
with `λ - ρ` in the open dominant Weyl chamber and a nontrivial character `ψ` of `𝔸_K / K`,

`∫_{N(K) \ N(𝔸_K)} E(n, f₀) ψ̄(n) dn = ∫_{N(𝔸_K)} f₀(w₀ n) ψ̄(n) dn`,

the integral on the right converging absolutely. Kazhdan and Patterson derive it from "the
non-degeneracy of `e` and the Bruhat decomposition".

`KPEisensteinWhittakerUnfolding` states it for every restricted product cover with finite
coefficients and a lift `σ` of the rational points, with the Whittaker coefficient
`borelWhittakerCoefficient` and the Jacquet integral `kpPlaceSetWhittakerIntegral` over the whole
of `N(𝔸_K)`. The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

/-- The unfolding of the Whittaker coefficient of the Eisenstein series of Kazhdan and Patterson
(§II.2, p. 120). Let the coefficient group be finite, let `ω` be a quasicharacter of
`H̃_{n,𝔸} Z̃_𝔸` extending `ε` with real exponent `λ` such that `λ - ρ` lies in the open dominant
Weyl chamber, let `f ∈ 𝓕₀(ω)`, let `μ` be the Haar measure on `𝔸_K` with `meas(𝔸_K / K) = 1`,
and let `ψ` be a nontrivial continuous character of `𝔸_K` trivial on `K`. Then the function
`Y ↦ f(σ(P_{w₀})⁻¹ ñ(Y))` on the coordinates of `N(𝔸_K)` is integrable for the product of copies
of `μ`, and the Whittaker coefficient at `1` of the Eisenstein series `E(·, f)` for `ψ` is the
Jacquet integral `∫_{N(𝔸_K)} f(σ(P_{w₀})⁻¹ ñ(Y)) ψ̄(∑ᵢ Y_{i,i+1}) dY`. -/
def KPEisensteinWhittakerUnfolding : Prop :=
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
      IsKPEisensteinDominant l →
    ∀ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ →
    ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
    ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      (letI : MeasurableSpace (Adeles K) := borel _
       letI := D.adelicTopology
       Integrable
        (fun Y => f ((σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹ *
          borelUnipotentLift (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
            (weylInversionMatrix Fin.revPerm Y)))
        (Measure.pi fun _ => μ)) ∧
      (letI := D.adelicTopology
       borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
          (kpEisensteinSeries D σ f) 1 =
        kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
          Set.univ f 1)

end Langlands.KazhdanPatterson
