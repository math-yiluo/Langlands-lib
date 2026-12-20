import Langlands.Galois.FiniteField.Frobenius
import Langlands.Galois.Local.SeparableUnramifiedCompletionFrobenius
import Langlands.LocalField.LaurentSeries

/-! # Completed unramified integers of a Laurent series field -/

noncomputable section

namespace Langlands.LocalGalois.Separable.UnramifiedCompletion

open ValuativeRel

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

universe u

/-- Coordinates on the completed maximal unramified disc, over the original
power series ring and compatible with arithmetic Frobenius. -/
def UnramifiedLaurentDiscStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K] [IsAlgClosure k K],
    let F := LaurentSeries k
    ∃ e : PowerSeries K ≃+* Integers F,
      (∀ x : PowerSeries k, e (PowerSeries.map (algebraMap k K) x) =
        algebraMap 𝒪[F] (Integers F) (LocalField.Laurent.powerSeriesEquivIntegers k x)) ∧
      ∀ x : PowerSeries K, arithmeticFrobenius F (e x) =
        e (PowerSeries.map (Galois.FiniteField.arithmetic k K).toRingHom x)

end Langlands.LocalGalois.Separable.UnramifiedCompletion
