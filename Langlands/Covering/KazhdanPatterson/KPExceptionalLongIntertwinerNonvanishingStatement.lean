import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement
import Langlands.Covering.GenuineBorelConstantTerm

/-!
# Nonvanishing of the normalized long intertwining operator at an exceptional point

Let `ω` be an exceptional quasicharacter for the number field cover of `GL_r(𝔸_K)` built from the
Hilbert symbol of Kazhdan and Patterson. On p. 114 of their *Metaplectic forms* they define the
normalized long intertwining operator

`Ĩ_{w₀}(f₀, ω) = lim_{ω' → ω} (∏_{α>0} L((ω')_α^n))^{-1} I_{w₀}(f₀, ω')`

and factor it as a product of local operators. This module states that `Ĩ_{w₀}` does not vanish on
`𝓕₀(ω)`. For a pure tensor in the second realization of `𝓕₀(ω)` with spherical components at almost
all places and nonzero local images at the remaining places, every factor is nonzero.

`KPExceptionalLongIntertwinerNonvanishingProperties` formulates the assertion for a cover given by
restricted-product cocycle data with coefficients killed by `n`.
`KPExceptionalLongIntertwinerNonvanishingStatement` asserts it for the Kazhdan–Patterson cover built
from their Hilbert symbol. The statement is not proved here.
-/

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

universe u w

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- Nonvanishing of the normalized long intertwining operator on the cover given by `D`, with the
lift `σ` of the rational points and the measure `μ` on `𝔸_K`. For every exceptional quasicharacter
`ω` of `kpPowerCenterPreimage D c` extending `ε`, with real exponent `λ`, let `χ i j` (`i < j`) be its
root characters and `Λ i j` their completed L-functions. Let `Iw` and the open set `U` satisfy the
defining properties of the continued long intertwining integral: where `λ + Re ν - ρ` lies in the
open dominant Weyl chamber, `I_{w₀} (F ν) g = ‖t‖^{w₀ν} Iw ν f g` for the flat family `F` through
`f ∈ 𝓕₀(ω)`, the longest permutation `w₀ = Fin.revPerm` and the diagonal `t` of an Iwasawa
factorization of the image of `g`, where `(w₀ν)ᵢ = ν (w₀ i)`; for every `f ∈ 𝓕₀(ω)` and every `g`
the function `ν ↦ Iw ν f g` is meromorphic with domain of holomorphy `U`. Then for every limit `Ĩ`
of `Iw` at `0` on `𝓕₀(ω)`, normalized as the residues (`IsKPExceptionalResidue`), some
`f ∈ 𝓕₀(ω)` has `Ĩ f ≠ 0`. -/
def KPExceptionalLongIntertwinerNonvanishingProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Iw : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
            ∀ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
              IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
              letI := D.adelicTopology
              borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                  Fin.revPerm (F ν) g =
                borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) U) →
      ∀ Ĩ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
        IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Iw U Ĩ →
        ∃ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, Ĩ f ≠ 0

end Properties

/-- Nonvanishing of the normalized long intertwining operator of Kazhdan and Patterson at the
exceptional points (§II.1, p. 114), for the number field cover of `GL_r(𝔸_K)` built from the Hilbert
symbol of Kazhdan and Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter
`c`, and its rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every
injective character `ε : μ_n(K) →* ℂˣ` and every additive Haar measure `μ` on `𝔸_K` with
`meas(𝔸_K / K) = 1`, the cover satisfies `KPExceptionalLongIntertwinerNonvanishingProperties`. -/
def KPExceptionalLongIntertwinerNonvanishingStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection r K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v)))
    (ε : rootsOfUnity n K →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K))),
    Function.Injective ε → IsCovolumeOneAdeleHaar μ →
    KPExceptionalLongIntertwinerNonvanishingProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson
