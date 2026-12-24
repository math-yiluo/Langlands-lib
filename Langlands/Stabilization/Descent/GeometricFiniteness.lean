import Langlands.Stabilization.Descent.ClassFiniteness
import Langlands.Stabilization.Descent.StableGeometric

/-! # Pointwise finiteness of the stable geometric expansion -/

noncomputable section

open scoped Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global StableCorrespondence Endoscopy.Weighted.OrbitalGerm

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

def Input.CrossesAt (A : Input F V) (v : V)
    (O : (atCompletion A.X.space v.val).Class) (C : Set (PlaceGroupPoints F A.G v.val)) : Prop :=
  ∃ p ∈ O.val, A.coord v.val p.val ∈ C

/-- Compact control of endoscopic correspondence at one place at a time. -/
def Term.CompactTransfer {A B : Input F V} {D : A.X.Datum} (e : Term A B D) : Prop :=
  ∀ (v : V) (C : Set (PlaceGroupPoints F A.G v.val)), IsCompact C →
    ∃ C' : Set (PlaceGroupPoints F B.G v.val), IsCompact C' ∧
      ∀ O, A.CrossesAt v O C → ∀ P ∈ fibre (e.charts v) O, B.CrossesAt v P C'

namespace System

variable {S : System.{u} F V} {i : S.Inner}

/-- The height-zero support input from VI.4.3 in class coordinates. -/
def Expansion.WeightedSupport (E : S.Expansion i) : Prop :=
  ∀ j f, ∃ C : Set (E.group j).Product, IsCompact C ∧
    ∀ (O : (E.group j).Class) (a : (E.group j).Point), (E.group j).Projects a (members O) →
      (E.group j).HeightZero a → E.term j O f ≠ 0 → (E.group j).Crosses O C

/-- Compact finiteness of the coefficients and pointwise finiteness and linearity
of the stable expansion, under the specified geometric inputs. -/
def GeometricFinitenessStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V),
    (∀ i : S.Inner, (S.input i.val).GoodLevels) →
    (∀ i : S.Inner, Nonempty (S.input i.val).Invariants) →
    (∀ i : S.Inner, (S.input i.val).InvariantSupport) →
    (∀ (i : S.Inner) j, ((S.family i.val).term j).CompactTransfer) →
    (∀ (i : S.Inner) C, IsCompact C →
      {O | S.SA i O ≠ 0 ∧ (S.input i.val).Crosses O C}.Finite) ∧
    ((∀ (i : S.Inner) j, ((S.family i.val).term j).RationalLifting) →
      ∀ (i : S.Inner) (E : S.Expansion i), E.WeightedSupport →
        (∀ j f, (Function.support fun O => E.term j O f).Finite) ∧
        ∃! d : Dist (S.input i.val).stable, ∀ f, d f = E.Sgeom f)

end System

end Langlands.Stabilization.Descent.GeometricCoefficients
