import Langlands.Covering.KazhdanPatterson.KPKazhdanDensityStatement

/-! # The centralizer criterion for the support of a genuine character -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open Langlands.JacquetLanglands (IsRegularSemisimple)

attribute [local instance] trivialCoefficientAction

/-- The forward implication of the proposition of Flicker and Kazhdan, §3.
A good regular element lies over a central projection times a regular `n`-th power. -/
def KPGoodRegularSupportStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ r : ℕ, 0 < r →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H c)
    ∀ γ : G.Extension, IsRegularSemisimple (projection G γ) →
      IsGoodCoverElement (projection G) γ →
      ∃ (z : Subgroup.center G.Extension) (x : GeneralLinear r F),
        projection G γ = projection G z.val * x ^ n ∧ IsRegularSemisimple (x ^ n)

end Langlands.KazhdanPatterson
