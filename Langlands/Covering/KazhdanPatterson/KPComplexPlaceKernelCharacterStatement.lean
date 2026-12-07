import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover

/-! # The Steinberg kernel homomorphism at a complex place -/

namespace Langlands.KazhdanPatterson

open KTheory NumberField

universe u

/-- At a complex place of a number field containing a primitive `n`-th root of unity, a
homomorphism from the central type A Steinberg kernel to the `n`-th roots of unity is trivial
if it sends each torus defect to the inverse of the place pairing, in either convention. -/
def KPComplexPlaceKernelCharacterStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (w : InfinitePlace K) (r : ℕ),
    w.IsComplex →
    (typeASteinbergProjection r (placeCompletion K (.inr w))).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K (.inr w))) →
    ∀ (ρ : (typeASteinbergProjection r (placeCompletion K (.inr w))).ker →* rootsOfUnity n K)
      (H : (placeCompletion K (.inr w))ˣ →* (placeCompletion K (.inr w))ˣ →* rootsOfUnity n K),
      (H = kpNumberFieldPlacePairing hζ (.inr w) ∨
        H = WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inr w)) →
      (∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K (.inr w))ˣ),
        ρ (typeASteinbergDefect α a b) = (H a b)⁻¹) →
      ρ = 1

end Langlands.KazhdanPatterson
