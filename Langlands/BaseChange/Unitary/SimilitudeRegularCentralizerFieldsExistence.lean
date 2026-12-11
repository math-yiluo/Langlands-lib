import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! # Existence of the fields of a regular similitude centralizer -/

set_option autoImplicit false
set_option quotPrecheck false

open NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- A regular ordinary representative has a centralizer field which is the
compositum of the CM centre and the fixed field of the restricted involution. -/
def SimilitudeRegularCentralizerFieldsExistence
    {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
    [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
    [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
    [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
    (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l) : Prop :=
  let G := globalSimilitudeGroup D.basis D.involution.involution
  ∀ g : RationalGroupPoints k G,
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    ∃ (K P : Type) (fK : Field K) (fP : Field P)
        (_ : @NumberField K fK) (_ : @NumberField P fP)
        (_ : Algebra k K) (_ : Algebra K P) (_ : Algebra M P) (_ : Algebra k P)
        (_ : IsScalarTower k K P) (_ : IsScalarTower k M P)
        (_ : Algebra.IsQuadraticExtension K P) (_ : FiniteDimensional k K)
        (_ : FiniteDimensional K P),
      Algebra.IsPushout k M K P ∧ Nonempty (SimilitudeRegularCentralizerFields D K P g)

end Langlands.BaseChange.Unitary
