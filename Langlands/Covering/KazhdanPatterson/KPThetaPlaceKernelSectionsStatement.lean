import Langlands.Covering.KazhdanPatterson.KPLocalExceptionalSphericalWhittakerStatement

/-!
# Residues of pure tensors with a local factor in the kernel of the long intertwining integral

Kazhdan and Patterson (*Metaplectic forms*, §II.2, p. 118) regard the space `𝓕_*(ω')` as the
restricted tensor product of the local principal series `V(ω'_v)` and form the composite

`⊗_v V(ω'_v) → 𝓕₀(ω) → V_θ`, `f ↦ f₀ ↦ θ(f₀)`,

which, by Theorem II.2.1 (p. 118, a consequence of Theorem II.1.4), factors through the long
intertwining operator: `V_θ` is the restricted tensor product of the images
`V₀(ω'_v) = Im(I_{w₀} : V(ω'_v) → V(ω'_v)^{w₀})`. In particular, a pure tensor whose local factor
at one place lies in the kernel of the local long intertwining operator has residue `θ(f₀) = 0`.

This module states this consequence at an added place `v ∉ S`, for a pure tensor `f ∈ 𝓕_*(ω')`
spherical outside `S`: replacing the factor of `f` at `v` by a function `φ` induced from the local
character `χ_v = kpLocalSphericalCharacter D H hB ω' v` whose long intertwining integral
`kpLocalLongIntertwiningIntegral` vanishes gives again an element `f'` of `𝓕_*(ω')`, the image
`f₀' = ∑_t f'(σ(t) ·)` lies in `𝓕₀(ω)`, and `θ(f₀') = 0`. It defines

* `KPThetaPlaceKernelSectionsProperties`: the property on the cover given by `D`;
* `KPThetaPlaceKernelSectionsStatement`: the property on the number field cover of
  `KPThetaWhittakerStatement`.

The statement is not proved here.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

universe u v w

section PlaceKernelSections

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

open Classical in
/-- Residues of pure tensors with a factor in the kernel of the long intertwining integral at an
added place (Kazhdan and Patterson, §II.2, p. 118, with Theorem II.2.1). Let `ω`, `χ`, `Λ`, `Eis`,
`U` and the residue `θ` be as in `KPThetaWhittakerExpansionProperties`, `H` a family of local
maximal commutative subgroups as in `IsKPLocalMaximalAbelianFamily` and `ω'` a quasicharacter of
`H̃_{*,𝔸}` as in `IsKPStarCharacter`. There is a finite set `S₀` of places such that for every
finite `S ⊇ S₀`, every place `v ∉ S` and

* every nonzero `f ∈ 𝓕_*(ω')` with local factors `Φ w`: `f(x) = ∏_w Φ w (x_w)` for the image `x`
  in the adelic cover of every restricted family, `Φ w = 1` on the lifted level at every `w ∉ S`,
  and `f` right invariant under `D.liftedLevelAway S`;
* every Haar measure `μ_v` on `K_v` with `μ_v(𝒪_v) = 1`;
* every `φ` in `kpLocalInducedFunctions D hA v (H v) χ_v`, `χ_v = kpLocalSphericalCharacter D H hB
  ω' v`, with `kpLocalLongIntertwiningIntegral D hA v μv φ = 0`,

there are `f₀' ∈ 𝓕₀(ω)` and `f' ∈ 𝓕_*(ω')` with `f₀'(g) = ∑_t f'(σ(t) g)`, whose local factors are
those of `f` with the factor at `v` replaced by `φ` (`Function.update Φ v φ`), right invariant under
`D.liftedLevelAway (S ∪ {v})`, such that `θ(f₀') = 0`. The update and the set `S ∪ {v}` are formed
with classical decidable equality of places. -/
def KPThetaPlaceKernelSectionsProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
    ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
      IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ →
    ∀ H : ∀ v, Subgroup (D.localCocycle v).Extension, IsKPLocalMaximalAbelianFamily D H →
    ∀ (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
      (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
      (ω' : kpAdelicLocalProduct D H →* ℂˣ),
      IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' →
    ∃ S₀ : Finset (KTheory.NumberFieldPlace K), ∀ S, S₀ ⊆ S → ∀ v ∉ S,
      ∀ f ∈ (letI := D.adelicTopology;
          borelInducedFunctions (kpNumberFieldAdelicProjection D)
            (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H) hB ω'),
        f ≠ 0 →
      ∀ Φ : ∀ w, (D.localCocycle w).Extension → ℂ,
        (∀ w ∉ S, ∀ k ∈ D.liftedLevel w, Φ w k = 1) →
        (∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ w, Φ w (x w)) →
        (∀ y ∈ D.liftedLevelAway (S : Set (KTheory.NumberFieldPlace K)),
          ∀ g : D.cocycle.Extension, f (g * y) = f g) →
      ∀ μv : @Measure (placeCompletion K v) (borel (placeCompletion K v)), IsKPPlaceHaar v μv →
      ∀ φ ∈ kpLocalInducedFunctions D hA v (H v) (kpLocalSphericalCharacter D H hB ω' v),
        (∀ g, kpLocalLongIntertwiningIntegral D hA v μv φ g = 0) →
      ∃ f₀' ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∃ f' ∈ (letI := D.adelicTopology;
          borelInducedFunctions (kpNumberFieldAdelicProjection D)
            (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H) hB ω'),
        (∀ g : D.cocycle.Extension,
          f₀' g = ∑' t : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ,
            f' (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out t)) * g)) ∧
        (∀ x : D.RestrictedLocalCovers, f' (D.coverMap x) = ∏ᶠ w, Function.update Φ v φ w (x w)) ∧
        (∀ y ∈ D.liftedLevelAway ((insert v S : Finset (KTheory.NumberFieldPlace K)) :
            Set (KTheory.NumberFieldPlace K)),
          ∀ g : D.cocycle.Extension, f' (g * y) = f' g) ∧
        θ f₀' = 0

end PlaceKernelSections

/-- The residues of pure tensors with a factor in the kernel of the long intertwining integral,
`KPThetaPlaceKernelSectionsProperties`, on the number field cover of `KPThetaWhittakerStatement`
built from the Hilbert symbol of Kazhdan and Patterson, with its rational lift, for every injective
character `ε : μ_n(K) →* ℂˣ`. -/
def KPThetaPlaceKernelSectionsStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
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
    (ε : rootsOfUnity n K →* ℂˣ),
    Function.Injective ε →
    KPThetaPlaceKernelSectionsProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
