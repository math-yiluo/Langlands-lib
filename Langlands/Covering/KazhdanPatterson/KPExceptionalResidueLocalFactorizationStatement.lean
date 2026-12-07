import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement

/-!
# The residue map factors locally through the image of the intertwining integral

In the second inducing realization of `𝓕₀(ω)` (§II.1, pp. 108–109), finite level at `v` and the
finite index of the scalar inducing torus give a finite expansion in local sections at `v`.
Its coefficients retain joint smoothness in the archimedean variables. The long
intertwining integral splits into its `v` factor and its factor away from `v` in the convergence
chamber. Continuation and the normalization on p. 114 give the same splitting for the zero
condition at the exceptional point. The global kernel implication used on p. 118 transfers
vanishing of the normalized global operator to vanishing of the residue.

The resulting proposition at a finite place `v` says that `𝓕₀(ω)` is spanned by the ranges of the
linear maps `T : V(P) → 𝓕₀(ω)` that intertwine with right translation through `j_v` and satisfy
`θ (T x) = 0` for every `x` in the kernel of `I : V(P) → V(^{w₀}P)`.

It defines

* `rightTranslationIntertwiners ρ j W`, the linear maps from the space of a representation `ρ` of
  `G` into a space `W` of functions on `X` that intertwine `ρ` with right translation through
  `j : G →* X` (the maps over which `IsRightTranslationIsotypic` quantifies)
* `KPExceptionalResidueLocalFactorizationProperties` and
  `KPExceptionalResidueLocalFactorizationStatement`, the associated propositions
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

section Intertwiners

variable {G X V : Type*} [Group G] [Group X] [AddCommGroup V] [Module ℂ V]

/-- The linear maps `T` from the space of `ρ` into the space `W` of functions on `X` that
intertwine `ρ` with right translation through `j`: `T (ρ g x) (y) = T x (y * j g)` for all `g`,
`x` and `y`. -/
def rightTranslationIntertwiners (ρ : Representation ℂ G V) (j : G →* X)
    (W : Submodule ℂ (X → ℂ)) : Set (V →ₗ[ℂ] (X → ℂ)) :=
  {T | (∀ x, T x ∈ W) ∧ ∀ g x, T (ρ g x) = Whittaker.rightTranslation ℂ X (j g) (T x)}

end Intertwiners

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

/-- The local factorization property for the supplied Steinberg data, with adelic cocycle data
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` and the lift `σ` of the
rational points. Let `ω`, `l`, `χ`, `Λ`, `Eis`, `U`, the residue `θ` of
`Eis` at `0` on `𝓕₀(ω) = kpEisensteinSections D c σ hOpen hπ hA hσ ω`, the finite place `v`, the
local splitting data `D_v`, the inducing data `P`, the lift `g` of the longest permutation `w₀`, the
Haar measure `μ` and the standard intertwining integral `I : V(P) → V(^{w₀}P)` be as in
`KPThetaFiniteComponentProperties`. Then `𝓕₀(ω)` lies in the span of the ranges of the linear maps
`T : V(P) → 𝓕₀(ω)` that intertwine the principal series of `P` with right translation through
`j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding` (`rightTranslationIntertwiners`) and satisfy
`θ (T x) = 0` for every `x` with `I x = 0`. -/
def KPExceptionalResidueLocalFactorizationProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
    IsKPAdelicExceptionalCharacter D₀ c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin r → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ F : (Fin r → ℂ) → (D₀).cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D₀) f F →
          Eis ν f = kpEisensteinSeries D₀ σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ g : (D₀).cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
    ∀ θ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ,
      IsKPExceptionalResidue D₀ (kpEisensteinSections D₀ c σ hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω) Λ Eis U θ →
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
              ∀ x, I x = 0 → θ (T x) = 0},
            LinearMap.range T

end Properties

/-- **The residue map factors locally through the image of the intertwining integral.** For the
number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with kernel homomorphisms sending the torus
defects to the inverse symbol, `hcoeff`), with parameter `c`, and its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, for every injective character
`ε : μ_n(K) →* ℂˣ`, the cover satisfies `KPExceptionalResidueLocalFactorizationProperties`. -/
def KPExceptionalResidueLocalFactorizationStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε),
    KPExceptionalResidueLocalFactorizationProperties hζ c hc ρ hJ s hs hOpen hπ
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε hε

end Langlands.KazhdanPatterson
