import Langlands.Stabilization.Descent.ExceptionalParameters

/-! # The exceptional residual for one geometric occurrence -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients

universe u

namespace DescentResidual

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {S : System.{u} F V} (P : S.Parameters) (j : S.I)

/-- Local classes above the exceptional product parameters of VII.3.5. -/
def classes : Set (S.input j).Class :=
  (P.data j).chiV ⁻¹' (P.data j).exceptionalV

/-- Parameter and localization inputs before applying X.8.5. -/
structure Reduction : Prop where
  centre : (P.data j).CentreCompatibility
  rational : ∀ i, (P.data i).RationalLocalization
  endoscopic : P.EndoscopicLocalization
  away : ¬ (S.input j).X.QuasiSplitInner →
    ∀ x ∉ (P.data j).exceptional, P.AE j x = (P.data j).invariant x

/-- The comparison used to form the geometric side for the spectral theorem. -/
def Reduced : Prop :=
  ∀ O ∉ classes P j, S.AE j O = (S.input j).invariant O

end DescentResidual

open DescentResidual

/-- Localization of the entire defect before applying the orbital
independence theorem and recovery at each exceptional global parameter. -/
def DescentResidualStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} (P : S.Parameters) (j : S.I), Reduction P j →
    (classes P j).Finite ∧ Reduced P j ∧
    (∀ x ∈ (P.data j).exceptional, ∃! O, O ∈ classes P j ∧
      (P.data j).fibre O = {x} ∧ S.AE j O = P.AE j x ∧
      (S.input j).invariant O = (P.data j).invariant x) ∧
    (∀ O, S.AE j O ≠ (S.input j).invariant O ↔
      ∃ x ∈ (P.data j).exceptional, x ∈ (P.data j).fibre O ∧
        P.AE j x ≠ (P.data j).invariant x) ∧
    ((∀ O ∈ classes P j, S.AE j O = (S.input j).invariant O) ↔
      ∀ x, P.AE j x = (P.data j).invariant x)

end Langlands.Stabilization.Descent
