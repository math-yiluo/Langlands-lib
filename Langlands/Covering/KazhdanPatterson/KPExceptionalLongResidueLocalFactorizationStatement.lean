import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationStatement
import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Covering.GenuineEisensteinContinuation

/-!
# The normalized long intertwining operator factors locally at a finite place

Kazhdan and Patterson (§II.1, p. 114) define the normalized long intertwining operator
`Ĩ_{w₀}(f, ω) = lim_{ω' → ω} (∏_{α>0} L((ω')_α^n))^{-1} I_{w₀}(f, ω')` at an exceptional
quasicharacter `ω` and factor it as a product of local long intertwining integrals, using
Proposition II.1.2 (p. 110). At a finite place `v` this factorization shows that `𝓕₀(ω)` is
spanned by the images of local intertwining maps `T` with `Ĩ_{w₀} (T x) = 0` whenever the local
long intertwining integral kills `x`. The proof of Theorem II.2.1 (p. 118) uses this, through the
kernel comparison of `Ĩ_{w₀}` with the residue `θ`.

This module states that fact as `KPExceptionalLongResidueLocalFactorizationStatement`. It has
the form of `KPExceptionalResidueLocalFactorizationStatement`, with the residue `θ` of the
Eisenstein series replaced by a limit `Ĩ` of the continued long intertwining integral at `0`,
normalized as the residues (`IsKPExceptionalResidue`). The module states the proposition and
does not prove it.

It defines

* `KPExceptionalLongResidueLocalFactorizationProperties`, the property for given cover data, lift
  `σ` of the rational points and measure on `𝔸_K`;
* `KPExceptionalLongResidueLocalFactorizationStatement`, the property for the Hilbert-symbol cover
  of Kazhdan and Patterson and every additive Haar measure on `𝔸_K` with `meas(𝔸_K / K) = 1`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K r →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
  (μA : @Measure (Adeles K) (borel (Adeles K)))

/-- The local factorization property of the normalized long intertwining operator, for the
supplied Steinberg data, with adelic cocycle data
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, the lift `σ` of the
rational points and the measure `μA` on `𝔸_K`. Let `ω`, `l`, `χ` and `Λ` be as in
`KPExceptionalGlobalKernelProperties`: an exceptional quasicharacter of
`kpPowerCenterPreimage D c` extending the coefficient character `ε`, with real exponent `l`, its
root characters `χ i j` and their completed L-functions `Λ i j`. Let `Iw ν f` and the open set `U`
satisfy the defining properties of the continued long intertwining integral in
`KPExceptionalGlobalKernelProperties`: where `l + Re ν - ρ` lies in the open dominant Weyl
chamber, `I_{w₀} (F ν) g = ‖t‖^{w₀ν} Iw ν f g` for the longest permutation `w₀ = Fin.revPerm`, the
flat family `F` through `f ∈ 𝓕₀(ω)` and the diagonal `t` of an Iwasawa factorization of the image of
`g`, where `(w₀ν)ᵢ = ν (w₀ i)`; and for every `f ∈ 𝓕₀(ω)` and every `g` the function
`ν ↦ Iw ν f g` is meromorphic with domain of holomorphy `U`. Let `Ĩ` be a limit of `Iw` at `0` on
`𝓕₀(ω)` normalized as the residues (`IsKPExceptionalResidue D (𝓕₀(ω)) Λ Iw U Ĩ`). Let the finite
place `v`, the local splitting data `D_v`, the inducing data `P`, the lift `g` of `w₀`, the Haar
measure `μ` and the standard intertwining integral `I : V(P) → V(^{w₀}P)` be as in
`KPExceptionalResidueLocalFactorizationProperties`. Then `𝓕₀(ω)` lies in the span of the ranges of
the linear maps `T : V(P) → 𝓕₀(ω)` that intertwine the principal series of `P` with right
translation through `j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`
(`rightTranslationIntertwiners`) and satisfy `Ĩ (T x) = 0` for every `x` with `I x = 0`. -/
def KPExceptionalLongResidueLocalFactorizationProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
    IsKPAdelicExceptionalCharacter D₀ c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Iw : (Fin r → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ F : (Fin r → ℂ) → (D₀).cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D₀) f F →
          ∀ (x : (D₀).cocycle.Extension) (t : Fin r → Ideles K),
            IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D₀ x) t →
            letI := (D₀).adelicTopology
            borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ
                (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ) μA
                Fin.revPerm (F ν) x =
              borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f x) →
      (∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ x : (D₀).cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f x) U) →
    ∀ Ĩ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ,
      IsKPExceptionalResidue D₀ (kpEisensteinSections D₀ c σ hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω) Λ Iw U Ĩ →
    ∀ v : HeightOneSpectrum (𝓞 K),
    ∀ Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)),
      @IsHomeomorph _ _ _ Dv.topology (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs) →
    ∀ P : KPPrincipalSeriesCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
        (kpFinitePlaceCoefficientCharacter hζ v ε hε),
      (∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r)
          (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)))
        (hz : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs z.1.1 ∈
            kpPowerCenterPreimage D₀ c),
        P.centralCharacter z = ω ⟨_, hz⟩) →
    ∀ (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (hg : projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) g =
        GeneralLinear.permutation r (HeightOneSpectrum.adicAbv K v).Completion Fin.revPerm),
      letI := Dv.topology
      let U' := kpIntertwiningSubgroup (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
        (kpFinitePlace_natCast_ne_zero v) g
      letI : MeasurableSpace U' := kpIntertwiningBorel
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv (kpFinitePlace_natCast_ne_zero v) g
      ∀ μ : Measure U', μ.IsHaarMeasure →
      ∀ I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg),
        HasKPIntertwiningIntegral (kpFinitePlace_natCast_ne_zero v) P hg μ I →
        kpEisensteinSections D₀ c σ hOpen hπ
            (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω ≤
          ⨆ T ∈ {T ∈ rightTranslationIntertwiners
              (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj.representation
              (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs)
              (kpEisensteinSections D₀ c σ hOpen hπ
                (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω) |
              ∀ x, I x = 0 → Ĩ (T x) = 0},
            LinearMap.range T

end Properties

/-- **The normalized long intertwining operator factors locally at a finite place.** For the
number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with kernel homomorphisms sending the torus
defects to the inverse symbol, `hcoeff`), with parameter `c`, and its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, for every injective character
`ε : μ_n(K) →* ℂˣ` and every additive Haar measure `μA` on `𝔸_K` with `meas(𝔸_K / K) = 1`, the cover
satisfies `KPExceptionalLongResidueLocalFactorizationProperties`. -/
def KPExceptionalLongResidueLocalFactorizationStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (μA : @Measure (Adeles K) (borel (Adeles K))),
    IsCovolumeOneAdeleHaar μA →
    KPExceptionalLongResidueLocalFactorizationProperties hζ c hc ρ hJ s hs hOpen hπ
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε hε μA

end Langlands.KazhdanPatterson
