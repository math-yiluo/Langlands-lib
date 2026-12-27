import Langlands.Stabilization.Descent.DiagramCharacter
import Langlands.Stabilization.Descent.EllipticSupport

/-! # The vanishing cases of MW VII.3.7 -/

noncomputable section

namespace Langlands.Stabilization.Descent.GeometricCoefficients.System.Parameters

open Global

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {S : System.{u} F V} (P : S.Parameters) (R : P.Places) (D : P.Centralizers)
  (L : P.SplitModels D) (K : P.Characters)

/-- The four simultaneous conditions of VII.3.7. -/
def DescentLocus (i : S.I) (x : (P.data i).Param) : Prop :=
  (R i).GoodLevel x ∧ (L.space i).Elliptic x ∧ (R i).Realized x ∧ (K i).Admissible x

/-- Local comparisons and rational-class hypotheses for the two support arguments. -/
structure SupportData where
  diagrams : P.LocalDiagrams
  outside : P.OutsideChanges R
  germs : P.DescentGerms R D
  characters : P.CharacterDiagrams R outside K
  support : ∀ i, (P.data i).RationalSupport
  localization : ∀ i, (P.data i).RationalLocalization
  places : ∀ i, (R i).RationalPlaces
  coordinates : ∀ i, (P.data i).RationalCoordinates (L.space i)
  ellipticity : ∀ i, (P.data i).RationalEllipticity (R i)
  comparison : ∀ i, (K i).RationalComparison
  central : ∀ i, (K i).RationalSupport

/-- The part of VII.3.3 left after VII.3.7. -/
def RestrictedDescent : Prop :=
  ∀ i x, P.DescentLocus R D L K i x → x ∉ (P.data i).exceptional →
    (P.data i).invariant x = P.expansion R D i x

/-- Two-sided vanishing in VII.3.7, including exceptional parameters,
and the resulting restriction of the comparison in VII.3.3. -/
def DescentCasesStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (P : S.Parameters) (R : P.Places) (D : P.Centralizers) (L : P.SplitModels D)
    (K : P.Characters), P.SupportData R D L K →
    (∀ i x, (R i).Good x → ¬ P.DescentLocus R D L K i x →
      (P.data i).invariant x = 0 ∧ P.expansion R D i x = 0) ∧
    (P.VII33Statement R D ↔ P.RestrictedDescent R D L K)

end Langlands.Stabilization.Descent.GeometricCoefficients.System.Parameters
