import Langlands.GroupScheme.IntegralModel.GeneralLinearLattice
import Langlands.GroupScheme.IntegralModel.CongruenceTower

/-! # Matrix entries of the standard general linear congruence groups -/

universe u

open AlgebraicGeometry

namespace Langlands.GroupScheme.GeneralLinear

/-- In the fraction-field points of the standard general linear model, a positive
congruence level consists of exactly the matrices whose difference from the identity
has all entries in the image of the corresponding maximal-ideal power. -/
def StandardCongruenceMatrixEntryStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (n : ℕ) (r : ℕ+)
    (g : rationalPoints (groupScheme (Fin n) (CommRingCat.of K))),
    let A : Matrix (Fin n) (Fin n) K := rationalPointsEquiv n (CommRingCat.of K) g
    g ∈ (standardIntegralModel R K (Fin n)).congruenceSubgroupAt r ↔
      ∀ i j : Fin n, ∃ x : R, x ∈ (IsLocalRing.maximalIdeal R) ^ (r : ℕ) ∧
        algebraMap R K x = A i j - (1 : Matrix (Fin n) (Fin n) K) i j

end Langlands.GroupScheme.GeneralLinear
