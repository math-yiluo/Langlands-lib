import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! # The number of rational lifts in a twisted norm fibre -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open NumberField
open Langlands.GroupScheme Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- The upper cocentre kernel receives an obstruction which detects rational
lifts, with the same localization kernel counting the lifts in each nonempty fibre. -/
def SimilitudeTwistedLiftCount {k M L B K P : Type}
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
  let H := restrictedSimilitudeGroup D.basis D.involution.involution L
  let τ := unitGaloisAut k L G D.generator
  ∃ obstruction : SimilitudeTwistedAdelicClasses D g → a.upperCocentre.ker,
    ∀ (y : normOneSubgroup k H)
      (hy : IsSimilitudeAdelicNormClass (AffineWeil.unit k L G) τ l g y.val),
    Nonempty (SimilitudeRationalLifts (rationalNormOneSubgroup k H)
      (normOneAut k τ).toMonoidHom y ≃
        Fin (if obstruction (Quotient.mk _ ⟨y, hy⟩) = 1 then Nat.card a.localization.ker else 0))

end Langlands.BaseChange.Unitary
