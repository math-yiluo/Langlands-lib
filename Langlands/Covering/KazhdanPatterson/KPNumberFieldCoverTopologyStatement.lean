import Langlands.Covering.KazhdanPatterson.KPFinitePlaceLocalCover
import Langlands.Covering.KazhdanPatterson.LocalSplitTopology
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicGL

/-! # Levels, splittings and topologies for the number field covers of Kazhdan–Patterson

The statements of §II of Kazhdan–Patterson in the Library (for example
`KPThetaWhittakerCriteriaStatement`) take as data, besides the kernel homomorphisms `ρ`, subgroups
`J w` of the special linear groups over the completions, equal to the integral points at the places
prime to `n`, splittings `s w` of the local covers over them, and topologies on the local factors of
the adelic cocycle data `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` making them topological
groups, with the lifted levels open at almost all places and the projections local homeomorphisms.
Kazhdan and Patterson use the splitting of the local covers over the integral points at the places
prime to `n` (their Proposition 0.1.2) and the topology of the local covers.
`KPNumberFieldCoverTopologyStatement` asserts that such data exist, with the topology at one finite
place `v` prescribed by local splitting data of the local cover
`WeilHilbertSymbol.kpFinitePlaceLocalCocycle` through the isomorphism
`WeilHilbertSymbol.kpFinitePlaceCoverEquiv`. The statement is not proved here.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open IsDedekindDomain NumberField KTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Let `K` be a number field containing a primitive `n`-th root of unity, `c` an integer and `ρ`
homomorphisms on the kernels of the type A Steinberg projections at the places of `K`, sending
every torus defect to the inverse of the place pairing `WeilHilbertSymbol.kpNumberFieldPlacePairing`
(`hcoeff`). Let `v` be a finite place and `Dv` local splitting data for the local cover
`WeilHilbertSymbol.kpFinitePlaceLocalCocycle` at `v`. Then there are subgroups `J w` of the special
linear groups, equal to the integral points at the places of `kpNumberFieldTamePlaces`, splittings
`s w` of the pushout covers over them, and topologies on the local factors of the adelic cocycle
data `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` such that every factor is a topological group,
the lifted levels are open at almost all places, every projection to the linear group is a local
homeomorphism, and at `v` the isomorphism `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` is a
homeomorphism onto the local cover with the topology of `Dv`. -/
def KPNumberFieldCoverTopologyStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ w : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K w)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K w)))
    (ρ : ∀ w : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K w)).ker →* rootsOfUnity n K),
    (∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹) →
    ∀ (v : HeightOneSpectrum (𝓞 K))
      (Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ))),
    ∃ (J : ∀ w : KTheory.NumberFieldPlace K,
        Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K w)))
      (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
        J w = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings w))
      (s : ∀ w : KTheory.NumberFieldPlace K,
        J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
      (hs : ∀ w (x : J w), (s w x).right = x.val)
      (τ : ∀ w, TopologicalSpace
        ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          w).Extension),
      (∀ w, @IsTopologicalGroup _ (τ w) _) ∧
      (∀ᶠ w in Filter.cofinite, @IsOpen _ (τ w)
        ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel w :
          Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
            w).Extension)) ∧
      (∀ w, @IsLocalHomeomorph _ _ (τ w) _
        (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          w))) ∧
      @IsHomeomorph _ _ (τ (.inl v)) Dv.topology
        (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs)

end Langlands.KazhdanPatterson
