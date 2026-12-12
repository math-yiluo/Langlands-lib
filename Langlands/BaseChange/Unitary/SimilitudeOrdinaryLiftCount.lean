import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! # The number of rational lifts in an ordinary stable fibre -/

set_option autoImplicit false

open NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- The ordinary fibre count for a rational parameter whose centralizer
is a quadratic extension of its fixed field with the indicated norm. -/
def SimilitudeOrdinaryLiftCount {k M L B K P : Type}
    [Field k] [NumberField k] [IsTotallyReal k]
    [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
    [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
    [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
    [Field K] [NumberField K] [Field P] [NumberField P]
    [Algebra k K] [Algebra K P] [Algebra M P] [Algebra k P]
    [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsQuadraticExtension K P]
    [FiniteDimensional k K] [FiniteDimensional K P] {n l : ℕ}
    (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)
    {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
    (_ : SimilitudeRegularCentralizerFields D K P g)
    (a : SimilitudeNormCohomologyMaps k K P M n l) : Prop :=
  let G := globalSimilitudeGroup D.basis D.involution.involution
  ∀ x : normOneSubgroup k G, IsSimilitudeAdelicStableClass g x.val →
    Nonempty (SimilitudeRationalLifts (rationalNormOneSubgroup k G) (MonoidHom.id _) x ≃
      Fin (Nat.card a.localization.ker))

end Langlands.BaseChange.Unitary
