import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons

/-! # The corrected star on regular block powers -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open JacquetLanglands (IsRegularSemisimple)

attribute [local instance] trivialCoefficientAction

/-- Compatibility of the corrected star with the cochain-one block comparison.
The projection of either lift is the block embedding of the powers. -/
def KPRegularBlockStarStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    ∀ (r : ℕ) (B : BlockShape r), 0 < B.length → ∀ x : B.Levi F,
      IsRegularSemisimple (B.leviEmbedding F x ^ n) →
      (kpTwistedStarMap hn (K r) H c (B.leviEmbedding F x)).left =
        ∏ i, (kpTwistedStarMap hn (K (B.size i)) H c (x i)).left

end Langlands.KazhdanPatterson

