import Langlands.Endoscopy.Weighted.SplitGrading
import Langlands.Endoscopy.Nonstandard.LatticeCoefficientAOne

/-! # Split rank one transport at every integral depth -/

noncomputable section

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Nonstandard.AOne
open Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted.AOnePair

/-- Multiplication by two on the rational characters and on the cocharacters. -/
def doubling : Isogeny based based := Isogeny.homothety based (Units.mk0 2 (by norm_num))

/-- A toral vector given by its value on the weight one. -/
def point {R : Type*} [Field R] (x : R) : ToralPoint based R :=
  (LinearMap.ringLmapEquivSelf ℤ ℤ R).symm x

/-- Regularity and the explicit leading vectors before and after doubling. -/
def Realizes {k F : Type*} [Field k] [Finite k] [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (A : FieldFrame k F) (n : ℤ) : Prop :=
  let x := A.uniformizer ^ n
  ∃ h : ToralUnits doubling F,
    toralTransport doubling F h (point x) = point (2 * x) ∧
    HasToralLabel A.splitGrading (point x) [((n : ℚ), point (1 : k))] ∧
    HasToralLabel A.splitGrading (point (2 * x)) [((n : ℚ), point (2 : k))]

/-- A nontrivial comparison for two actual local fields with the same residue coordinates.
The corrected coefficient is two, and the two leading vectors are one and two at depth `n`. -/
def AOnePairStatement {k F L : Type*} [Field k] [Finite k] [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (A : FieldFrame k F) (B : FieldFrame k L) (n : ℤ) : Prop :=
  ringChar k ≠ 2 →
    LocalField.residueCardinality F = LocalField.residueCardinality L ∧
    firstIndex doubling = 2 ∧ secondIndex doubling = 1 ∧ GoodPrime doubling (ringChar k) ∧
    value doubling = 2 ∧
    (∃ h : ToralUnits doubling k,
      transportLabel doubling h [((n : ℚ), point (1 : k))] = [((n : ℚ), point (2 : k))]) ∧
    Realizes A n ∧ Realizes B n

end Langlands.Endoscopy.Weighted.AOnePair
