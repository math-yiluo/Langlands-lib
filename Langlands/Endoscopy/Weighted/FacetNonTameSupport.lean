import Langlands.Endoscopy.Weighted.FacetImageMatch
import Langlands.Endoscopy.Weighted.FacetFixerSteps

/-! # Support of the full fixer action at a rational position -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u

namespace Wild

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

/-- Nonvanishing of the indicated block, counting the toral part as one block. -/
def Active (z : Residues R k) : Option R → Prop
  | none => z.1 ≠ 0
  | some a => z.2 a ≠ 0

/-- A direction vanishing on the roots with tame values. -/
def Direction (R : Set D.I) (p : ℕ) (v w : ToralPoint D ℚ) : Prop :=
  ∀ a : R, ¬ p ∣ (v (D.datum.root a)).den → w (D.datum.root a) = 0

/-- Pullback of directions along the relation from input to output blocks. -/
structure Compatible (p : ℕ) (v : ToralPoint D ℚ) (J : Option R → Option R → Prop) : Prop where
  row : ∀ a, ∃ b, J a b
  col : ∀ b, ∃ a, J a b
  toral : J none none
  tame : ∀ a b, J a b → ¬ p ∣ (coordShift v a - coordShift v b).den
  pull : ∀ w, Direction R p v w → ∃ w', Direction R p v w' ∧
    ∀ a b, J a b → coordShift w' a = coordShift w b

end Wild

/-- One relation on coordinate blocks controls all depths for an element of the full fixer. -/
def NonTameSupportStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    ∀ (f : C.Coordinates) (g : rationalPoints C.G), C.Fixes v g →
      ∃ J : Option R → Option R → Prop, Wild.Compatible (ringChar k) v J ∧
        ∀ (d : ℚ) (X X' : f.lattice v d), X'.val = g • X.val →
          ∀ b, Wild.Active (f.leading v d X') b → ∃ a, Wild.Active (f.leading v d X) a ∧ J a b

end Langlands.Endoscopy.Weighted.Facet
