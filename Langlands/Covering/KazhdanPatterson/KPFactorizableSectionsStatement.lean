import Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction

/-!
# The realization of `𝓕₀(ω)` through a maximal abelian subgroup of the torus cover

Kazhdan and Patterson (pp. 108–109) apply the global Stone–von Neumann comparison in the torus
variable of the sections of their Eisenstein series: the average
`f ↦ (g ↦ ∫ (ω_*(h) δ_B^{1/2}(h))⁻¹ f(h g) dh)` over the compact quotient
`H̃_{*,𝔸} / (H̃_{*,𝔸} ∩ H*_k H̃_{n,𝔸} Z̃_𝔸)` identifies the space `𝓕₀(ω)` with the space of
functions on the adelic cover induced from the quasicharacter `ω_*` of the maximal abelian
subgroup `H̃_{*,𝔸}`. The identification commutes with right translations and with the Borel
intertwining integrals, and a section right invariant under the lifted maximal compact subgroups
outside a finite set of places corresponds to a section that factors, outside that set, as a
product of the normalized spherical vectors of the local induced representations. This module
states this for the number field cover built from the Hilbert symbol of Kazhdan and Patterson.

The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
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
/-- The realization of `𝓕₀(ω)` through `H̃_{*,𝔸}` on the cover given by `D` with the lift `σ` of
the rational points (Kazhdan and Patterson, pp. 108–109). Let `ω` be a quasicharacter of
`H̃_{n,𝔸} Z̃_𝔸 = kpPowerCenterPreimage D c` as in `IsKPEisensteinCharacter`, `H` a family of
local maximal abelian subgroups as in `IsKPLocalMaximalAbelianFamily` with restricted product
`H̃_{*,𝔸} = kpAdelicLocalProduct D H` containing `H̃_{n,𝔸} Z̃_𝔸` and contained in `H̃_𝔸`, `ω'` a
quasicharacter of `H̃_{*,𝔸}` as in `IsKPStarCharacter`, and `μ` a probability measure on the
quotient `kpStarQuotient D c σ H` (with its quotient topology and Borel sets) invariant under
`H̃_{*,𝔸}`. Write `Φ = kpSectionAverage` for the average
`g ↦ ∫ (ω'(h) δ_B^{1/2}(h))⁻¹ f(h g) dμ`. Then:

* for every `f ∈ 𝓕₀(ω)` (`kpEisensteinSections`) and every `g` the integrand is integrable;
* `Φ` is a linear isomorphism from `𝓕₀(ω)` onto the space `𝓕_*(ω')` of functions induced from
  `ω'` (`borelInducedFunctions` for `H̃_{*,𝔸}` and the unipotent lifts of the cover);
* `Φ` commutes with right translations, and `f ∈ 𝓕₀(ω)` and `Φ f` are right invariant under the
  same elements of the cover;
* when the exponent `λ` of `ω` satisfies `λᵢ - λᵢ₊₁ > 1` (`IsKPEisensteinDominant`), where all
  the Borel intertwining integrals converge absolutely, `Φ` intertwines them: for every
  additive Haar measure `μA` on `𝔸_K` with `meas(𝔸_K / K) = 1`, every permutation `w`, the
  conjugate `H' = x H̃_{*,𝔸} x⁻¹` by `x = σ(P_w)` (contained in `H̃_𝔸`), the conjugate
  character `ω''(x h x⁻¹) = ω'(h)` and every invariant probability measure `μ'` on
  `H' / (H' ∩ H*_k H̃_{n,𝔸} Z̃_𝔸)`, the intertwining integral `borelIntertwiningIntegral` of
  `Φ f` is the average for `H'`, `ω''` and `μ'` of the intertwining integral of `f`;
* for every finite set `T` of places such that every place `v` outside `T` is a finite place
  with `|n|_v = 1` at which the lifted level is open and its intersection with the torus
  preimage (the lift of the integral torus) lies in `H v`, and `ω'` is trivial on the
  elements of `H v` in the lifted level (`ω'` is unramified at `v`), and every `f ∈ 𝓕₀(ω)` right
  invariant under the lifted levels at the places outside `T`, there are a function `φ` of the
  components at the places of `T` and normalized spherical vectors `F v` at the places `v`
  outside `T` (`IsKPNormalizedSphericalVector`) with
  `Φ f (x) = φ((x_v)_{v ∈ T}) ∏_{v ∉ T} F v (x_v)` for the image `x` in the adelic cover of
  every restricted family of local elements. -/
def KPFactorizableSectionsProperties : Prop :=
  letI := D.adelicTopology
  ∀ ω : kpPowerCenterPreimage D c →* ℂˣ, IsKPEisensteinCharacter D c σ ε ω →
  ∀ H : ∀ v, Subgroup (D.localCocycle v).Extension, IsKPLocalMaximalAbelianFamily D H →
  ∀ (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
    (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
    (ω' : kpAdelicLocalProduct D H →* ℂˣ),
    IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' →
  letI : MeasurableSpace (kpStarQuotient D c σ H) := borel _
  ∀ μ : Measure (kpStarQuotient D c σ H), IsProbabilityMeasure μ →
    SMulInvariantMeasure (kpAdelicLocalProduct D H) (kpStarQuotient D c σ H) μ →
  (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
    Integrable (kpSectionAverageIntegrand (kpNumberFieldAdelicProjection D)
      (kpAdelicLocalProduct D H) (kpRationalPowerCenterSubgroup D c σ)
      (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω' f g) μ) ∧
  (∃ e : kpEisensteinSections D c σ hOpen hπ hA hσ ω ≃ₗ[ℂ]
      borelInducedFunctions (kpNumberFieldAdelicProjection D)
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H)
        (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω',
    ∀ f, ((e f : borelInducedFunctions (kpNumberFieldAdelicProjection D)
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H)
        (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω') : D.cocycle.Extension → ℂ) =
      kpSectionAverage (kpNumberFieldAdelicProjection D) (kpAdelicLocalProduct D H)
        (kpRationalPowerCenterSubgroup D c σ)
        (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω' μ f) ∧
  (∀ (f : D.cocycle.Extension → ℂ) (x g : D.cocycle.Extension),
    kpSectionAverage (kpNumberFieldAdelicProjection D) (kpAdelicLocalProduct D H)
        (kpRationalPowerCenterSubgroup D c σ)
        (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω' μ (fun y => f (y * x)) g =
      kpSectionAverage (kpNumberFieldAdelicProjection D) (kpAdelicLocalProduct D H)
        (kpRationalPowerCenterSubgroup D c σ)
        (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω' μ f (g * x)) ∧
  (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ x : D.cocycle.Extension,
    (∀ g, f (g * x) = f g) ↔
      ∀ g, kpSectionAverage (kpNumberFieldAdelicProjection D) (kpAdelicLocalProduct D H)
          (kpRationalPowerCenterSubgroup D c σ)
          (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω' μ f (g * x) =
        kpSectionAverage (kpNumberFieldAdelicProjection D) (kpAdelicLocalProduct D H)
          (kpRationalPowerCenterSubgroup D c σ)
          (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω' μ f g) ∧
  (∀ l : Fin r → ℝ, IsKPEisensteinExponent D c ω l → IsKPEisensteinDominant l →
    ∀ μA : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μA →
    ∀ (w : Equiv.Perm (Fin r)) (H' : Subgroup D.cocycle.Extension),
      H' = (kpAdelicLocalProduct D H).map
        (MulAut.conj (σ (GroupScheme.GeneralLinear.permGL K w))).toMonoidHom →
    ∀ (hT' : H' ≤ kpAdelicTorusPreimage D) (ω'' : H' →* ℂˣ),
      (∀ (h : kpAdelicLocalProduct D H) (h' : H'),
        (h' : D.cocycle.Extension) = σ (GroupScheme.GeneralLinear.permGL K w) * h *
          (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ → ω'' h' = ω' h) →
    letI : MeasurableSpace (H' ⧸ (kpRationalPowerCenterSubgroup D c σ).subgroupOf H') := borel _
    ∀ μ' : Measure (H' ⧸ (kpRationalPowerCenterSubgroup D c σ).subgroupOf H'),
      IsProbabilityMeasure μ' →
      SMulInvariantMeasure H' (H' ⧸ (kpRationalPowerCenterSubgroup D c σ).subgroupOf H') μ' →
    ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
      borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μA w
          (kpSectionAverage (kpNumberFieldAdelicProjection D) (kpAdelicLocalProduct D H)
            (kpRationalPowerCenterSubgroup D c σ)
            (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω' μ f) g =
        kpSectionAverage (kpNumberFieldAdelicProjection D) H'
          (kpRationalPowerCenterSubgroup D c σ)
          (hT'.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω'' μ'
          (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μA w
            f) g) ∧
  ∀ T : Finset (KTheory.NumberFieldPlace K),
    (∀ v ∉ T, v ∈ kpNumberFieldTamePlaces (K := K) n ∧
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension) ∧
      D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v ∧
      ∀ m ∈ D.liftedLevel v ⊓ H v, ∀ h : kpAdelicLocalProduct D H,
        (h : D.cocycle.Extension) = D.localEmbedding v m → ω' h = 1) →
    ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      (∀ v ∉ T, ∀ k ∈ D.liftedLevel v, ∀ g, f (g * D.localEmbedding v k) = f g) →
      ∃ (φ : (∀ v : T, (D.localCocycle v).Extension) → ℂ)
        (F : ∀ v, (D.localCocycle v).Extension → ℂ),
        (∀ v ∉ T, IsKPNormalizedSphericalVector D hOpen hπ hA σ hσ H
          (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω' v (F v)) ∧
        ∀ x : D.RestrictedLocalCovers,
          kpSectionAverage (kpNumberFieldAdelicProjection D) (kpAdelicLocalProduct D H)
              (kpRationalPowerCenterSubgroup D c σ)
              (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω' μ f (D.coverMap x) =
            φ (fun v => x v.1) * ∏ᶠ v : {v // v ∉ T}, F v (x v)

end Properties

/-- The realization of `𝓕₀(ω)` through `H̃_{*,𝔸}` of Kazhdan and Patterson (pp. 108–109) for the
number field cover of `GL_r(𝔸_K)` built from their Hilbert symbol
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, and its rational
splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every injective character
`ε : μ_n(K) →* ℂˣ` and all topologies on the local covers making them topological groups, with the
lifted levels open at almost all places and the projections to `GL_r(K_v)` local homeomorphisms,
the cover satisfies `KPFactorizableSectionsProperties`. -/
def KPFactorizableSectionsStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ),
    Function.Injective ε →
    KPFactorizableSectionsProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
