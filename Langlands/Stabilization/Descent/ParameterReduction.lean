import Langlands.Stabilization.Descent.ParameterLocalization

/-! # Coefficient theorems and passage from global parameters to local classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global GroupScheme StableCorrespondence
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- Adjoint conjugacy of twisted subsets in rational origin coordinates.
The lift to the geometric group is required to have central Galois discrepancy. -/
def AdjointConjugate {k : Type} [Field k] [CharZero k] (B : Space k)
    (U U' : Set (rationalPoints B.group)) : Prop :=
  let extend := baseChangeBasePoint (toAlgebraicClosure k) B.group
  let twist := (GroupScheme.baseChange (toAlgebraicClosure k)).mapIso B.twist
  ∃ g : Bar B, (∀ σ, g * (conjugate B σ g)⁻¹ ∈ Subgroup.center (Bar B)) ∧
    (rationalTwist twist).conj g '' (extend '' U) = extend '' U'

namespace Input

variable (A B : Input F V)

/-- The twisted hyperspecial coset at a finite place outside `V`. -/
def levelSet (v : FinitePlace F) (h : (Sum.inr v : Place F) ∉ V) :
    Set (rationalPoints (atCompletion A.X.space (.inr v)).group) :=
  letI := (atCompletion A.X.space (.inr v)).reductive.isAffineHom
  letI := isAffine_of_isAffineHom (atCompletion A.X.space (.inr v)).group.X.hom
  letI := Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology
    (Geometric.AtPlace F (.inr v)) (atCompletion A.X.space (.inr v)).group.X
  (fun g => (rationalTwist (atCompletion A.X.space (.inr v)).twist).left g
    (A.levels v h).val.origin) '' ↑(A.levels v h).val.K

/-- Two occurrences of the same triplet in the same test coordinates,
with placewise adjoint-conjugate levels. -/
def RelatedLevels : Prop :=
  A.X = B.X ∧ A.ordinary = B.ordinary ∧
  ∀ (v : FinitePlace F) (h : (Sum.inr v : Place F) ∉ V),
    ∃ U, HEq U (B.levelSet v h) ∧
      AdjointConjugate (atCompletion A.X.space (.inr v)) (A.levelSet v h) U

end Input

namespace System

/-- VI.5.2(1), separated from stability. -/
def HyperspecialStatement {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (S : System.{u} F V) : Prop :=
  ∀ (i j : S.Inner), (S.input i.val).RelatedLevels (S.input j.val) →
    ∀ (O : (S.input i.val).Class) (R : (S.input j.val).Class),
      HEq O R → HEq (S.SA i O) (S.SA j R)

/-- VI.5.2 on the quasi-split inner occurrences. -/
def VI52Statement {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (S : System.{u} F V) : Prop :=
  (∀ (i : S.Inner) O, (S.input i.val).IsStable (S.SA i O)) ∧ S.HyperspecialStatement

/-- VI.5.4 for an arbitrary triplet. -/
def VI54Statement {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (S : System.{u} F V) : Prop :=
  ∀ (i : S.I) O, S.AE i O = (S.input i).invariant O

namespace Parameters

/-- VII.1.10(i) at all global parameters. -/
def VII110iStatement {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} (P : S.Parameters) : Prop :=
  ∀ (i : S.I) x, P.AE i x = (P.data i).invariant x

/-- VII.1.10(ii), including VII.1.10(1). -/
def VII110iiStatement {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} (P : S.Parameters) : Prop :=
  (∀ (i : S.Inner) x, (S.input i.val).IsStable (P.SA i x)) ∧
  ∀ (i j : S.Inner), (S.input i.val).RelatedLevels (S.input j.val) →
    ∀ (x : (P.data i.val).Param) (y : (P.data j.val).Param),
      HEq x y → HEq (P.SA i x) (P.SA j y)

/-- Keep the global parameter coordinates and the fibres of localization
fixed when changing hyperspecial spaces. -/
def SameParameters {S : System.{u} F V} (P : S.Parameters) : Prop :=
  ∀ (i j : S.Inner), (S.input i.val).RelatedLevels (S.input j.val) →
    (P.data i.val).Param = (P.data j.val).Param ∧
    ∀ (O : (S.input i.val).Class) (R : (S.input j.val).Class), HEq O R →
      HEq ((P.data i.val).fibre O) ((P.data j.val).fibre R)

/-- Consequences of the three identities of VII.1.12. The last implication
uses equality only at the parameters above the class in question. -/
def ParameterReductionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (P : S.Parameters),
    (∀ i O, SumsOn ((P.data i).fibre O) (P.data i).invariant ((S.input i).invariant O)) →
    (∀ i O, SumsOn ((P.data i).fibre O) (P.AE i) (S.AE i O)) →
    (∀ (i : S.Inner) O, SumsOn ((P.data i.val).fibre O) (P.SA i) (S.SA i O)) →
    (P.SameParameters → P.VII110iiStatement → S.VI52Statement) ∧
    (P.VII110iStatement → S.VI54Statement) ∧
    ∀ (i : S.I) (O : (S.input i).Class),
      (∀ x ∈ (P.data i).fibre O, P.AE i x = (P.data i).invariant x) →
      S.AE i O = (S.input i).invariant O

end Parameters

end System

end Langlands.Stabilization.Descent.GeometricCoefficients
