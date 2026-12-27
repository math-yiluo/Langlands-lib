import Langlands.Stabilization.Descent.NonstandardComparison
import Langlands.Stabilization.Descent.NonstandardGerm
import Langlands.Stabilization.Descent.ExceptionalParameters

/-! # The exceptional correction in MW VII.9.7 -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard
open scoped Local

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A B : Pinned F} {P Q : Pins V} {U : Ordinary.{u} A V} {W : Ordinary.{u} B V}

/-- An auxiliary exceptional parameter and the two descended test functions
in VII.9.7 (2), in fixed Haar coordinates. -/
structure Auxiliary (U : Ordinary.{u} A V) (W : Ordinary.{u} B V) where
  system : GeometricCoefficients.System.{u} F V
  parameters : system.Parameters
  index : system.I
  z : (parameters.data index).Param
  exceptional : z ∈ (parameters.data index).exceptional
  first : (system.input index).ordinary.Test → U.input.ordinary.Test
  second : (system.input index).ordinary.Test → W.input.ordinary.Test
  constant : ℂˣ

namespace Comparison

variable (D : Comparison P Q) (C : Chart U P) (E : Chart W Q) (L : Auxiliary U W)

/-- Matching of product tests in a neighborhood of the nilpotent fibre. -/
def near (f : TestFamily P) (g : TestFamily Q) : Prop :=
  ∀ v, ∃ p q, CommonParameter (D.triple v) (D.dg v) (D.dh v) p q ∧
    (D.data v).MatchesNear p q (f v) (g v)

/-- Lift any first test germ using the same second test as a match for
both that germ and the first descended test. -/
def Lifts : Prop :=
  ∀ f, ∃ t h g, C.Extends h (L.first t) ∧ E.Extends g (L.second t) ∧
    D.near h g ∧ D.near f g

/-- The sign of the discrepancy is second minus first. -/
def difference (t : (L.system.input L.index).ordinary.Test) : ℂ :=
  E.value D.dh (L.second t) - C.value D.dg (L.first t)

/-- The corrected version of VII.8.4 (1) in the exceptional calculation. -/
def Corrected : Prop :=
  ∀ t, L.parameters.AE L.index L.z ((L.system.input L.index).ordinary.classOf t) =
    (L.parameters.data L.index).invariant L.z ((L.system.input L.index).ordinary.classOf t) +
      (L.constant : ℂ) * D.difference C E L t

end Comparison

/-- Cancellation of the correction by exceptional VI.5.4 and recovery of
the tensor correspondence from the lifted germs. -/
def NonstandardDefectStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : Pinned F) (V : Finset (Place F))
    (U : Ordinary.{u} A V) (W : Ordinary.{u} B V) (P Q : Pins V)
    (C : Chart U P) (E : Chart W Q) (D : Comparison P Q) (L : Auxiliary U W),
    D.LocalConditions → C.GermConditions → E.GermConditions →
    (∀ H, C.Represents D.dg H → FiniteSlices D.first H) →
    (∀ H, E.Represents D.dh H → FiniteSlices D.second H) →
    (L.parameters.data L.index).CentreCompatibility →
    (∀ i, (L.parameters.data i).RationalLocalization) →
    L.parameters.EndoscopicLocalization → L.parameters.ExceptionalVI54Statement →
    D.Corrected C E L → D.Lifts C E L →
    L.parameters.AE L.index L.z = (L.parameters.data L.index).invariant L.z ∧
    (∀ t, D.difference C E L t = 0) ∧ D.Correspond C E

end Langlands.Stabilization.Descent.Nonstandard
