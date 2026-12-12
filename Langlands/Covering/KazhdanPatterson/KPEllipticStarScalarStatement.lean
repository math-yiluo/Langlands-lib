import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing

/-! # The corrected star lift on scalar translates of elliptic roots -/

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

/-- The star-map identity underlying the full-group case of Zou's Remark 3.3.
If `xⁿ` is regular elliptic, multiplication of `x` by a scalar `n`-th root of unity
leaves its corrected star lift unchanged. -/
def KPEllipticStarScalarStatement : Prop :=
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
    ∀ x : GeneralLinear r F, JacquetLanglands.IsRegularElliptic (x ^ n) →
    ∀ z : rootsOfUnity n F,
      kpTwistedStarMap hn K H c (GeneralLinear.scalar z.val * x) = kpTwistedStarMap hn K H c x

end Langlands.KazhdanPatterson
