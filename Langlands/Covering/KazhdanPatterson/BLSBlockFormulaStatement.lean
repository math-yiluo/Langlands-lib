import Langlands.Covering.KazhdanPatterson.BlockCocycle
import Langlands.Covering.KazhdanPatterson.SteinbergPushout

/-! # The normalized block formula on a standard Levi -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

/-- Banks–Levy–Sepanski, §3, Theorem 11, in the finite-exponent determinant pullbacks,
with the Kazhdan–Patterson twist on the determinant of the entire matrix. -/
def BLSBlockFormulaStatement : Prop :=
  ∀ {F A : Type u} [Field F] [CommGroup A] {s : ℕ} (_ : 0 < s) (B : BlockShape s)
    (hc : ∀ i, (typeASteinbergProjection (B.size i) F).ker ≤ Subgroup.center (TypeASteinbergGroup (B.size i) F))
    (hc' : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ρ : ∀ i, (typeASteinbergProjection (B.size i) F).ker →* A) (ρ' : (typeASteinbergProjection s F).ker →* A)
    (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ),
    (∀ i, Function.Injective (typeATorusQuotientProjection (B.size i) F)) →
    (∀ x y, H x y * H y x = 1) →
    (∀ i α x y, ρ i (typeASteinbergDefect α x y) = H⁻¹ x y) →
    (∀ α x y, ρ' (typeASteinbergDefect α x y) = H⁻¹ x y) →
    ∀ g h : B.Levi F,
      let κ (i : Fin B.length) := steinbergKPCocycle (hc i) (ρ i) n hn hA H 0
      steinbergKPCocycle hc' ρ' n hn hA H c (B.leviEmbedding F g, B.leviEmbedding F h) =
        blockLeviCocycle B κ H c (g, h)

end Langlands.KazhdanPatterson
