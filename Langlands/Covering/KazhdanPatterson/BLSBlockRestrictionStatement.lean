import Langlands.Covering.KazhdanPatterson.IntervalPermutations
import Langlands.Covering.KazhdanPatterson.SteinbergPushout

/-! # Restriction of the normalized Kazhdan–Patterson cocycle to one block -/

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

universe u

/-- Banks–Levy–Sepanski, §3, Corollary 9, in the finite-exponent determinant pullbacks.
The same determinant twist is used in the two ranks. -/
def BLSBlockRestrictionStatement : Prop :=
  ∀ {F A : Type u} [Field F] [CommGroup A] {r s : ℕ} (a : ℕ) (_ : 0 < r) (ha : a + r ≤ s)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (hc' : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ρ : (typeASteinbergProjection r F).ker →* A) (ρ' : (typeASteinbergProjection s F).ker →* A)
    (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ x : A, x ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ),
    Function.Injective (typeATorusQuotientProjection r F) →
    (∀ x y, H x y * H y x = 1) →
    (∀ α x y, ρ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    (∀ α x y, ρ' (typeASteinbergDefect α x y) = H⁻¹ x y) →
    ∀ g h : GeneralLinear r F,
      let j := glCoordinateEmbedding (intervalCoordinateEmbedding a ha)
      steinbergKPCocycle hc' ρ' n hn hA H c (j g, j h) =
        steinbergKPCocycle hc ρ n hn hA H c (g, h)

end Langlands.KazhdanPatterson
