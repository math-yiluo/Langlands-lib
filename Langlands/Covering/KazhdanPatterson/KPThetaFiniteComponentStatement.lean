import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageStatement
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceLocalCover

/-!
# The finite local components of the exceptional representation of Kazhdan and Patterson

Theorem II.2.1 of Kazhdan and Patterson (§II.2, p. 118) factors the representation `V_θ` of the
adelic cover spanned by the residues `θ(·, f₀)` of the Eisenstein series at an exceptional
quasicharacter `ω` as the restricted tensor product of the local representations
`V₀(ω_v) = Im(I_{w₀} : V(ω_v) → V(^{w₀}ω_v))`. This module states the consequence of the theorem at
each finite place `v`: as a representation of the local cover `G̃_v` by right translation, `V_θ`
is a sum of copies of `V₀(ω_v)`, and there is a nonzero equivariant map from `V₀(ω_v)` to `V_θ`.

It defines

* `IsRightTranslationIsotypic ρ j W`: a space `W` of functions on a group `X`, with a group `G`
  acting by right translation through `j : G →* X`, is the sum of the images of the equivariant
  linear maps from the representation `ρ` of `G` into `W`, and one of them is nonzero;
* `kpFinitePlaceCoefficientCharacter`, the faithful character of `μ_n(K_v)` corresponding to a
  faithful character of `μ_n(K)` through the completion embedding;
* `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`, the local cover of the local theory at a finite
  place `v`, included in the adelic cover through the isomorphism
  `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` and the local embedding at `v`;
* `KPThetaFiniteComponentProperties` and `KPThetaFiniteComponentStatement`, the assertion.

The statement is not proved here.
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

section Isotypic

variable {G X V : Type*} [Group G] [Group X] [AddCommGroup V] [Module ℂ V]

/-- The space `W` of functions on `X`, on which `G` acts by right translation through `j`, is
isotypic of type `ρ`: the images of the `G`-equivariant linear maps from `ρ` into `W` span `W`,
and at least one of these maps is nonzero. A map `T` is equivariant when
`T (ρ g x) (y) = T x (y * j g)` for all `g`, `x` and `y`. -/
def IsRightTranslationIsotypic (ρ : Representation ℂ G V) (j : G →* X)
    (W : Submodule ℂ (X → ℂ)) : Prop :=
  let Hom : Set (V →ₗ[ℂ] (X → ℂ)) := {T | (∀ x, T x ∈ W) ∧
    ∀ g x, T (ρ g x) = Whittaker.rightTranslation ℂ X (j g) (T x)}
  (∃ T ∈ Hom, T ≠ 0) ∧ W ≤ ⨆ T ∈ Hom, LinearMap.range T

end Isotypic

section FinitePlace

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))

/-- The faithful character `ε ∘ ι_v⁻¹` of the `n`-th roots of unity of the completion of `K` at the
finite place `v`, where `ι_v : μ_n(K) ≃ μ_n(K_v)` is induced by the completion embedding. -/
def kpFinitePlaceCoefficientCharacter (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) :
    FaithfulCoefficientCharacter (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  ⟨ε.comp (kpFinitePlaceCoefficientEquiv hζ v).symm.toMonoidHom,
    hε.comp (kpFinitePlaceCoefficientEquiv hζ v).symm.injective⟩

variable {r : ℕ} (c : ℤ)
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

/-- The cover of the local theory at the finite place `v`, with the Hilbert symbol of Kazhdan and
Patterson, included in the adelic cover: the inverse of `WeilHilbertSymbol.kpFinitePlaceCoverEquiv`
followed by the inclusion of the factor at `v`. -/
def WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding :
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension →*
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension := by
  classical
  exact ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localEmbedding
    (.inl v)).comp (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).symm.toMonoidHom

end FinitePlace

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

/-- The local components at the finite places of the exceptional representation, as given by
Theorem II.2.1 of Kazhdan and Patterson, on the number field cover built with their Hilbert symbol
from the supplied Steinberg data, with adelic cocycle data `D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`
and the lift `σ` of the rational points. Let `ω` be an exceptional quasicharacter of
`kpPowerCenterPreimage D c` extending `ε`, with real exponent `λ`, root characters `χ i j` and
their completed L-functions `Λ i j`, let `Eis` and `U` satisfy the defining properties of the
continued Eisenstein series as in `KPExceptionalResidueProperties`, let `θ` be a residue of `Eis`
at `0` on `𝓕₀(ω)`, and let `V_θ` be the span of the functions `θ f`, `f ∈ 𝓕₀(ω)`. Let `v` be a
finite place, `σ_v` the cocycle of the local theory on `GL_r(K_v)`
(`WeilHilbertSymbol.kpFinitePlaceLocalCocycle`), `e_v` the isomorphism
`WeilHilbertSymbol.kpFinitePlaceCoverEquiv` from the factor at `v` of the adelic cover, and `j_v`
the inclusion `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`. Let `D_v` be local splitting data
for `σ_v` whose topology makes `e_v` a homeomorphism, and let `P` be inducing data for `σ_v`, with
the faithful character `ε ∘ ι_v⁻¹` of `μ_n(K_v)`, whose central character agrees with `ω` through
`j_v`: `P(z) = ω(j_v z)` for each `z` in the centre of the covered torus whose image `j_v z` lies in
the power-centre preimage `kpPowerCenterPreimage`. For arbitrary kernel homomorphisms this guard
can fail. When `ρ (.inl v)` sends each torus defect to the inverse of the symbol of the references
at `v`, the centre of the covered torus lies over the diagonal matrices with coordinates
`(δ tᵢⁿ)ᵢ` for a scalar `δ` with `δ ^ (r - 1 + 2rc)` an `n`-th power (`torusScalarPowerSubgroup`);
inserted at `v` these lie in `kpPowerCenterImage`, so the guard holds for every central `z` and
the condition is then equality on the whole centre, the reading of the source.
`WeilHilbertSymbol.kpNumberFieldLocalCenterToAdelic` establishes this inclusion in the local
Bruhat model with coefficients `μ_n(K)`. Here the local model has coefficients `μ_n(K_v)`, and the
two models compare through the factor at `v` of the adelic cover, both comparisons lying over the
identity of `GL_r(K_v)`; this transport is not stated here, and the definition keeps the guard. Let
`g` lie over the longest
permutation `w₀`, and let `I` be the standard intertwining integral from `V(ω_v)` to
`V(^{w₀}ω_v)` for a Haar measure. Then `V_θ`, on which `G̃_v` acts by right translation through
`j_v`, is isotypic of type the image `V₀(ω_v)` of `I` (`IsRightTranslationIsotypic`). -/
def KPThetaFiniteComponentProperties : Prop :=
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
        IsRightTranslationIsotypic
          (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) I).obj.representation
          (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs)
          (Submodule.span ℂ (θ '' (kpEisensteinSections D₀ c σ hOpen hπ
            (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω : Set _)))

end Properties

/-- **Kazhdan–Patterson, Theorem II.2.1, at the finite places.** For the number field cover of
`GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with kernel homomorphisms sending the torus
defects to the inverse symbol, `hcoeff`), with parameter `c`, and its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, for every injective character
`ε : μ_n(K) →* ℂˣ`, the cover satisfies `KPThetaFiniteComponentProperties`: at every finite place
`v`, the span `V_θ` of the residues at an exceptional quasicharacter `ω` is, as a representation of
the local cover by right translation, isotypic of type `V₀(ω_v)`. -/
def KPThetaFiniteComponentStatement : Prop :=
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
    KPThetaFiniteComponentProperties hζ c hc ρ hJ s hs hOpen hπ
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε hε

end Langlands.KazhdanPatterson
