import Langlands.Global.Factors.CuspidalArchimedeanBlockModels
import Langlands.Global.Factors.CuspidalPairEisensteinSeries
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryHolomorphy

/-!
# Archimedean normalized block swaps for cuspidal place models

At a real or complex place, the normalized swap for two cuspidal standard blocks is
holomorphic and nonzero on an open half-plane containing the closed right half-plane,
assuming the archimedean unitary form of Mœglin and Waldspurger's Proposition I.10.
-/

set_option autoImplicit false

universe u

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Automorphic Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

/-- The cuspidal specialization of the archimedean unitary holomorphy statement.
At each infinite place the margin is uniform in the additive character and the
two complex parameters. -/
def CuspidalArchimedeanBlockSwapHolomorphyStatement : Prop :=
  UnitaryHolomorphyStatement →
  ∀ (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (r t : ℕ) (T : CuspidalOperatorRealization F r) (T' : CuspidalOperatorRealization F t),
    HasUnitaryCentralCharacter T → HasUnitaryCentralCharacter T' →
    (∀ (v : {v : NumberField.InfinitePlace F // v.IsReal}) (ds ds' : List RealBlock),
      T.realization.HasRealPlaceParameter v ds → T'.realization.HasRealPlaceParameter v ds' →
      let π : Blocks ℝ (blockShape r t) :=
        Fin.cons (realStandardBlock (r + 1) ds)
          (Fin.cons (realStandardBlock (t + 1) ds') finZeroElim)
      let τ := Equiv.swap (0 : Fin 2) 1
      ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℝˣ) (s : Fin 2 → ℂ), -ε < (s 0 - s 1).re →
        IsNormalizedHolomorphicAt realParameterSystem a τ π s ∧
          ∀ A, IsNormalizedValue realParameterSystem a τ π s A → A ≠ 0) ∧
    (∀ (v : {v : NumberField.InfinitePlace F // v.IsComplex})
      (ds ds' : List ComplexCharacterData)
      (hp : T.realization.HasComplexPlaceParameter v ds)
      (hp' : T'.realization.HasComplexPlaceParameter v ds'),
      let π : Blocks ℂ (blockShape r t) :=
        Fin.cons (complexStandardBlock (r + 1) ds (Nat.succ_pos r) hp.1)
          (Fin.cons (complexStandardBlock (t + 1) ds' (Nat.succ_pos t) hp'.1) finZeroElim)
      let τ := Equiv.swap (0 : Fin 2) 1
      ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℂˣ) (s : Fin 2 → ℂ), -ε < (s 0 - s 1).re →
        IsNormalizedHolomorphicAt complexParameterSystem a τ π s ∧
          ∀ A, IsNormalizedValue complexParameterSystem a τ π s A → A ≠ 0)

end Langlands.Global.CuspidalPairEisenstein
