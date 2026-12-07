import Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction

/-!
# The global Stone–von Neumann theorem for the adelic torus cover of Kazhdan and Patterson

Kazhdan and Patterson (§0.3, pp. 53–56, and §II.1, pp. 107–109) compare two realizations of the
representation of the preimage `H̃_𝔸` of the adelic diagonal torus with central character `ω`:
the functions induced from the quasicharacter `ω₀` of `H*_k H̃_{n,𝔸} Z̃_𝔸` that extends `ω` and is
trivial on the image `H*_k` of the rational torus, and the functions induced from a quasicharacter
`ω_*` of the maximal abelian subgroup `H̃_{*,𝔸}` extending `ω` and trivial on its rational
elements. The averaging map `f ↦ (x ↦ ∫ ω_*(h)⁻¹ f(h x) dh)` over the compact quotient
`H̃_{*,𝔸} / (H̃_{*,𝔸} ∩ H*_k H̃_{n,𝔸} Z̃_𝔸)`, with its invariant probability measure, is an
isomorphism of `H̃_𝔸`-representations between them, and both are irreducible. This module states
this for the number field cover built from the Hilbert symbol of Kazhdan and Patterson.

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
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- The global Stone–von Neumann comparison on the cover given by `D` with the lift `σ` of the
rational points (Kazhdan and Patterson, §0.3 and pp. 107–109). For every quasicharacter `ω` of
`H̃_{n,𝔸} Z̃_𝔸 = kpPowerCenterPreimage D c` as in `IsKPEisensteinCharacter`:

* `ω` has an extension `ω₀` to `H*_k H̃_{n,𝔸} Z̃_𝔸` trivial on `H*_k` (`IsKPRationalExtension`);
* for such `ω₀`, every family `H` of local maximal abelian subgroups as in
  `IsKPLocalMaximalAbelianFamily` with restricted product `H̃_{*,𝔸} = kpAdelicLocalProduct D H`
  containing `H̃_{n,𝔸} Z̃_𝔸` and contained in `H̃_𝔸`, and every quasicharacter `ω'` of `H̃_{*,𝔸}`
  as in `IsKPStarCharacter`, the quotient `Q = H̃_{*,𝔸} / (H̃_{*,𝔸} ∩ H*_k H̃_{n,𝔸} Z̃_𝔸)`
  (`kpStarQuotient`), with the quotient topology and its Borel sets, is compact and carries a
  probability measure invariant under `H̃_{*,𝔸}`;
* for every such measure `μ` (the Haar measure of `Q` of total mass one), the integrand
  `q ↦ ω'(h)⁻¹ f(h x)` is integrable for every `f` induced from `ω₀` and every `x ∈ H̃_𝔸`, and
  the average `kpTorusAverage` is a linear isomorphism from the functions on `H̃_𝔸` induced from
  `ω₀` onto those induced from `ω'` (continuous and of finite level, `kpTorusInducedFunctions`)
  which commutes with the right translations by `H̃_𝔸`; both representations of `H̃_𝔸` are
  irreducible. -/
def KPAdelicStoneVonNeumannProperties : Prop :=
  letI := D.adelicTopology
  haveI := D.adelic_isTopologicalGroup hOpen
  ∀ ω : kpPowerCenterPreimage D c →* ℂˣ, IsKPEisensteinCharacter D c σ ε ω →
    (∃ ω₀ : kpRationalPowerCenterSubgroup D c σ →* ℂˣ, IsKPRationalExtension D c σ ω ω₀) ∧
    ∀ ω₀ : kpRationalPowerCenterSubgroup D c σ →* ℂˣ, IsKPRationalExtension D c σ ω ω₀ →
    ∀ H : ∀ v, Subgroup (D.localCocycle v).Extension, IsKPLocalMaximalAbelianFamily D H →
    ∀ (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
      (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
      (ω' : kpAdelicLocalProduct D H →* ℂˣ),
      IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' →
    letI : MeasurableSpace (kpStarQuotient D c σ H) := borel _
    CompactSpace (kpStarQuotient D c σ H) ∧
      (∃ μ : Measure (kpStarQuotient D c σ H), IsProbabilityMeasure μ ∧
        SMulInvariantMeasure (kpAdelicLocalProduct D H) (kpStarQuotient D c σ H) μ) ∧
      ∀ μ : Measure (kpStarQuotient D c σ H), IsProbabilityMeasure μ →
        SMulInvariantMeasure (kpAdelicLocalProduct D H) (kpStarQuotient D c σ H) μ →
        (∀ f ∈ kpTorusInducedFunctions (kpNumberFieldAdelicProjection D) (kpAdelicTorusPreimage D)
            (kpRationalPowerCenterSubgroup D c σ)
            (kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ) ω₀,
          ∀ x : kpAdelicTorusPreimage D,
            Integrable (kpTorusAverageIntegrand (kpAdelicTorusPreimage D) (kpAdelicLocalProduct D H)
              (kpRationalPowerCenterSubgroup D c σ) hT ω' f x) μ) ∧
        ∃ e : kpTorusInducedFunctions (kpNumberFieldAdelicProjection D) (kpAdelicTorusPreimage D)
              (kpRationalPowerCenterSubgroup D c σ)
              (kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ) ω₀ ≃ₗ[ℂ]
            kpTorusInducedFunctions (kpNumberFieldAdelicProjection D) (kpAdelicTorusPreimage D)
              (kpAdelicLocalProduct D H) hT ω',
          (∀ f, ((e f : kpTorusInducedFunctions (kpNumberFieldAdelicProjection D)
              (kpAdelicTorusPreimage D) (kpAdelicLocalProduct D H) hT ω') :
                kpAdelicTorusPreimage D → ℂ) =
            kpTorusAverage (kpAdelicTorusPreimage D) (kpAdelicLocalProduct D H)
              (kpRationalPowerCenterSubgroup D c σ) hT ω' μ f) ∧
          (∀ (y : kpAdelicTorusPreimage D) f,
            e (kpTorusInducedRepresentation (kpNumberFieldAdelicProjection D)
                (kpAdelicTorusPreimage D) (kpRationalPowerCenterSubgroup D c σ)
                (kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ) ω₀ y f) =
              kpTorusInducedRepresentation (kpNumberFieldAdelicProjection D)
                (kpAdelicTorusPreimage D) (kpAdelicLocalProduct D H) hT ω' y (e f)) ∧
          (kpTorusInducedRepresentation (kpNumberFieldAdelicProjection D)
            (kpAdelicTorusPreimage D) (kpRationalPowerCenterSubgroup D c σ)
            (kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ) ω₀).IsIrreducible ∧
          (kpTorusInducedRepresentation (kpNumberFieldAdelicProjection D)
            (kpAdelicTorusPreimage D) (kpAdelicLocalProduct D H) hT ω').IsIrreducible

end Properties

/-- The global Stone–von Neumann comparison of Kazhdan and Patterson (§0.3, pp. 53–56, and
pp. 107–109) for the number field cover of `GL_r(𝔸_K)` built from their Hilbert symbol
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, and its rational
splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every injective character
`ε : μ_n(K) →* ℂˣ` and all topologies on the local covers making them topological groups, with the
lifted levels open at almost all places and the projections to `GL_r(K_v)` local homeomorphisms,
the cover satisfies `KPAdelicStoneVonNeumannProperties`. -/
def KPAdelicStoneVonNeumannStatement : Prop :=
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
    (_hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v)))
    (ε : rootsOfUnity n K →* ℂˣ),
    Function.Injective ε →
    KPAdelicStoneVonNeumannProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε

end Langlands.KazhdanPatterson
