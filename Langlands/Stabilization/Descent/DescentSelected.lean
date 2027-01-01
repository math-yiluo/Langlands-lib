import Langlands.Stabilization.Descent.DescentSeparation

/-! # Recovery from the inner children at the selected occurrence -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2500

namespace Langlands.Stabilization.Descent

open Langlands.Global GeometricCoefficients GeometricCoefficients.System.Parameters
open Endoscopy.Nonstandard Nonstandard Nonstandard.Local DescentMaximal DescentSeparation
open scoped Classical

universe u v w r

namespace DescentSelected

/-- Inputs used independently of the selected family of presentations. -/
structure Inputs : Prop where
  places : ParameterPlacesStatement.{u}
  sums : DescentFibreSums.Inputs.{u,v,w,r}
  fibre : DescentFibreSumsStatement.{u,v,w,r}
  scalar : DescentScalarStatement.{u,v,w,u}
  term : DescentSummandStatement.{u,v,w,r,u}
  separation : DescentSeparationStatement.{u,v,w,r}

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {G B : Pinned F} {T : Triple G B} {M : Presentations.{u}} {R : Presentation.{u} T V}
  (X : Calculation R M) (A : Diagram X.rest)

/-- Only the good parameters over the given exceptional class enter each
child comparison. -/
structure Children : Prop where
  outer : ¬ (X.L.system.input X.L.index).X.QuasiSplitInner
  good : (A.P X.L.index).Good X.L.z
  roots : X.L.parameters.RootComparison A.P
  stable : ∀ j y, (X.L.parameters.norm X.L.index j).onStab y = X.L.z →
    (A.P (X.L.system.child X.L.index j).val).Good y →
    X.L.parameters.SA (X.L.system.child X.L.index j) y =
      DescentReciprocal.value X.L.parameters A.P A.D (X.L.system.child X.L.index j) y

/-- The local, localization and numerical inputs apart from the two totals. -/
structure Data : Prop where
  chambers : A.H X.L.index = X.chambers
  counts : A.Counts
  comparisons : Diagram.Compared.{u,v,w,r} (R := R) A
  dimension : inductionBound T = X.L.rank
  positive : 0 < X.L.rank
  centre : (X.L.parameters.data X.L.index).CentreCompatibility
  rational : ∀ i, (X.L.parameters.data i).RationalLocalization
  localization : X.L.parameters.EndoscopicLocalization
  stableFirst : R.U.input.IsStable R.U.unipotent
  stableSecond : R.W.input.IsStable R.W.unipotent
  slicesFirst : ∀ J, R.C.Represents R.D.dg J → FiniteSlices R.D.first J
  slicesSecond : ∀ J, R.E.Represents R.D.dh J → FiniteSlices R.D.second J
  connected : ∀ v, Subsingleton (X.branches.R v).Γ
  separates : ∀ v, (X.branches.R v).Separates
  orbital : X.factors.Orbital
  products : X.factors.Products R.C R.E X.L X.test

end DescentSelected

/-- Recover the reciprocal expansion at the parent, then derive both exceptional
formulas for the original calculation, preserving its chambers and tests. -/
def DescentSelectedStatement : Prop :=
  (ParameterPlacesStatement.{u} →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
      {G B : Pinned F} {T : Triple G B} {M : Presentations.{u}} {R : Presentation.{u} T V}
      (X : Calculation R M) (A : Diagram X.rest), DescentSelected.Children X A →
      X.L.parameters.AE X.L.index X.L.z =
        DescentReciprocal.expansion X.L.parameters A.P A.D X.L.index X.L.z) ∧
  (DescentSelected.Inputs.{u,v,w,r} →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
      {G B : Pinned F} {T : Triple G B} {M : Presentations.{u}} {R : Presentation.{u} T V}
      (X : Calculation R M) (A : Diagram X.rest), DescentSelected.Children X A →
      DescentSelected.Data.{u,v,w,r} X A → X.Inputs)

end Langlands.Stabilization.Descent
