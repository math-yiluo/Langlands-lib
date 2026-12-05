import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicGL
import Langlands.Covering.GlobalMetaplecticTensorProductStatements

/-!
# Block commutation on the number field Kazhdan–Patterson cover

For the adelic Kazhdan–Patterson cover of `GL_r` over a number field `K` containing the `n`-th
roots of unity, built from the arithmetic Hilbert symbol or from the Hilbert symbol of Kazhdan and
Patterson, with the local Steinberg defects sent to the inverse symbol, this module states that
for every ordered block shape the elements of `GL̃^{(n)}_{r_i}(𝔸)` commute with the block cover
`GL̃_{r_j}(𝔸)` of every other block (`HasPowerBlockCommutation`). The property is algebraic and
is stated for every topology on the cover.

The statements are not proved here.
-/

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Global
open Langlands.GeneralLinear (BlockShape)
open Langlands.Covering.GenuineAutomorphic (HasPowerBlockCommutation)

attribute [local instance] trivialCoefficientAction

universe u

/-- Block commutation on the adelic cover built from the arithmetic Hilbert symbol: when the
local Steinberg defects are sent to the inverse of the arithmetic symbol, then for every ordered
block shape `B` of `r`, and every topology on the cover, the elements of `GL̃^{(n)}_{r_i}(𝔸)`
commute with `GL̃_{r_j}(𝔸)` for distinct blocks `i ≠ j`. -/
def KPArithmeticAdelicBlockCommutation : Prop :=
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
    (hs : ∀ v (x : J v), (s v x).right = x.val),
    (∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹) →
    ∀ [TopologicalSpace (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension]
      (B : BlockShape r),
      HasPowerBlockCommutation
        (kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)) B n

/-- Block commutation on the adelic cover built from the Hilbert symbol of Kazhdan and Patterson:
when the local Steinberg defects are sent to the inverse of that symbol, then for every ordered
block shape `B` of `r`, and every topology on the cover, the elements of `GL̃^{(n)}_{r_i}(𝔸)`
commute with `GL̃_{r_j}(𝔸)` for distinct blocks `i ≠ j`. -/
def WeilHilbertSymbol.KPAdelicBlockCommutation : Prop :=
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
    (hs : ∀ v (x : J v), (s v x).right = x.val),
    (∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹) →
    ∀ [TopologicalSpace
        (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension]
      (B : BlockShape r),
      HasPowerBlockCommutation
        (kpNumberFieldAdelicProjection
          (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)) B n

/-- Block commutation on both number field Kazhdan–Patterson covers, the one built from the
arithmetic Hilbert symbol and the one built from the Hilbert symbol of Kazhdan and Patterson. -/
def KPAdelicBlockCommutationStatement : Prop :=
  KPArithmeticAdelicBlockCommutation.{u} ∧ WeilHilbertSymbol.KPAdelicBlockCommutation.{u}

end Langlands.KazhdanPatterson
