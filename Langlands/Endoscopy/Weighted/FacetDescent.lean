import Langlands.Endoscopy.Weighted.FacetReduction

/-! # Rational descent to the common Lie grade -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard
universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Tame descent of the coordinates of every rational Lie vector. -/
def CoordinatesStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {t : Transport R k},
    C.Realizes t → Nonempty C.Coordinates

/-- The image of rational reduction satisfies simultaneous descent. -/
def FixedGradeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {t : Transport R k},
    C.Realizes t → ∀ (f : C.Coordinates) (v : ToralPoint D ℚ) (d : ℚ),
      t.Position v → (f.leading v d).range ≤ t.grade v d

/-- Every simultaneous fixed residue has an actual rational lift. -/
def LiftGradeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {t : Transport R k},
    C.Realizes t → ∀ (f : C.Coordinates) (v : ToralPoint D ℚ) (d : ℚ),
      t.Position v → t.grade v d ≤ (f.leading v d).range

/-- Common graded coordinates form a finite group. -/
def FiniteGradeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ), Finite (t.grade v d)

/-- The range theorem for the common Lie grade, combining both inclusions. -/
def DescentStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {t : Transport R k},
    C.Realizes t → Nonempty C.Coordinates ∧
      ∀ (f : C.Coordinates) (v : ToralPoint D ℚ) (d : ℚ), t.Position v →
        Finite (t.grade v d) ∧ (f.leading v d).range = t.grade v d

theorem descent_of_pieces (hC : CoordinatesStatement.{i,x,y,r,u})
    (hF : FixedGradeStatement.{i,x,y,r,u}) (hL : LiftGradeStatement.{i,x,y,r,u})
    (hfin : FiniteGradeStatement.{i,x,y,r}) : DescentStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t h
  refine ⟨hC h, fun f v d hv => ⟨hfin t v d, ?_⟩⟩
  exact le_antisymm (hF h f v d hv) (hL h f v d hv)

end Langlands.Endoscopy.Weighted.Facet
