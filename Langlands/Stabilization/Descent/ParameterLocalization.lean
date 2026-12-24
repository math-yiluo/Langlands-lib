import Langlands.Stabilization.Descent.ParameterCoefficients

/-! # Localization of the global parameter expansions in MW VII.1.12 -/

noncomputable section

open scoped Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global StableCorrespondence Endoscopy.Weighted.OrbitalGerm

universe u

/-- A sum with only finitely many nonzero contributions in the indicated set. -/
def SumsOn {α M : Type*} [AddCommMonoid M] (s : Set α) (d : α → M) (v : M) : Prop :=
  (s ∩ Function.support d).Finite ∧ (∑ᶠ x ∈ s, d x) = v

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace Input.Parameters

variable {A : Input F V} (P : A.Parameters)

def fibre (O : A.Class) : Set P.Param := {x | P.loc x = P.chiV O}

/-- The rational coefficient sum of VI.2.7 and compatibility of the class labels
with localization as in the diagram of VII.1.4. -/
def RationalLocalization : Prop :=
  (∀ c : A.LocalClass, SumsOn {C | P.atV C = c} P.coeff (A.coeff c)) ∧
  ∀ (C : A.GlobalClass) (O : A.Class), (P.atV C).val ∈ rationalClasses O ↔ P.label C ∈ P.fibre O

end Input.Parameters

namespace System.Parameters

variable {S : System.{u} F V} (P : S.Parameters)

/-- Include all classes with the right local parameter, even if they have
no corresponding class in the original space. -/
def localFibre (i : S.I) (j : (S.family i).J) (O : (S.input i).Class) :
    Set (S.input (S.child i j).val).Class :=
  {Q | P.normV i j ((P.data (S.child i j).val).chiV Q) = (P.data i).chiV O}

/-- Inputs for the endoscopic part of the regrouping in VII.1.12. -/
def EndoscopicLocalization : Prop :=
  (∀ i : S.Inner, Function.Surjective (P.data i.val).chiV) ∧
  ∀ i (j : (S.family i).J),
    (∀ y, (P.data i).loc ((P.norm i j).onStab y) =
      P.normV i j ((P.data (S.child i j).val).loc y)) ∧
    (∀ O, (P.localFibre i j O).Finite) ∧
    (∀ O, endoscopicClasses ((S.family i).term j).charts O ⊆ P.localFibre i j O) ∧
    ∀ Q, (¬ ∃ O, Q ∈ endoscopicClasses ((S.family i).term j).charts O) →
      ((S.family i).term j).weightedMap (S.SA (S.child i j) Q) = 0

/-- The three local class sums of VII.1.12, including their finite support,
and the principal datum convention at parameters. -/
def ParameterLocalizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (P : S.Parameters), (∀ i, (P.data i).RationalLocalization) → P.EndoscopicLocalization →
    (∀ i O, SumsOn ((P.data i).fibre O) (P.data i).invariant ((S.input i).invariant O)) ∧
    (∀ i O, SumsOn ((P.data i).fibre O) (P.AE i) (S.AE i O)) ∧
    (∀ (i : S.Inner) O, SumsOn ((P.data i.val).fibre O) (P.SA i) (S.SA i O)) ∧
    ∀ i : S.Inner, P.AE i.val = (P.data i.val).invariant

end System.Parameters

end Langlands.Stabilization.Descent.GeometricCoefficients
