import Langlands.Ngo.GoodCharacteristic
import Langlands.Ngo.ToralQuotient
import Langlands.Algebra.RootValuation.OrbitIntegrality
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Integrality of Cartan lifts at fixed discriminant order -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open RootValuation

/-- A matrix formed by translating a family of toral functions by the Weyl group. -/
def orbitMatrix {k ι X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum ι X Y) (f : P.weylGroup → toralAlgebra k X) :
    Matrix P.weylGroup P.weylGroup (toralAlgebra k X) :=
  Matrix.of fun i g => toralAction k P g (f i)

/-- Some orbit determinant has invariant square dividing a power of the
discriminant in the invariant ring. -/
def ToralOrbitDeterminantStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [IsAlgClosed k] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Fintype P.weylGroup] [DecidableEq P.weylGroup]
    (b : P.Base), GoodCharacteristic k b →
    ∃ (f : P.weylGroup → toralAlgebra k X) (q : toralInvariants k P) (n : ℕ),
      q.val = (orbitMatrix P f).det ^ 2 ∧ q ∣ rootDiscriminant k P ^ n

/-- A series-valued point with integral invariant values is coefficientwise
integral if its discriminant has unit leading coefficient. -/
def ToralOrbitIntegralStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [IsAlgClosed k] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b →
    ∀ (K : Type*) [Field K] (R : ValuationSubring K) (y : toralAlgebra k X →+* PowerSeries K)
      (d : ℕ), (∀ p : toralInvariants k P, ∀ n, PowerSeries.coeff n (y p.val) ∈ R) →
      UnitLeadingTerm R d (y (rootDiscriminant k P).val) →
      ∀ f : toralAlgebra k X, ∀ n, PowerSeries.coeff n (y f) ∈ R

end Langlands.Ngo.DeltaCodimension
