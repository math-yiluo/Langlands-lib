import Langlands.Stabilization.Global.HeckeTwist
import Langlands.Stabilization.Global.HeckeProper

/-! # Change of auxiliary data in the global discrete comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global

universe w u
variable {F : Type} [Field F] [NumberField F]

/-- Transformation of the two sides of orbital matching by the same
row multiplier, allowing a simultaneous change of the source test. -/
structure HeckeRows {X X' Y Y' : HeckeStage F} (M : HeckeMatching X Y)
    (M' : HeckeMatching X' Y') (p : X.D.space →ₗ[ℂ] X'.D.space) (T : HeckeTwist Y Y') where
  row : Y'.Regular → Y.Regular
  weight : Y'.Regular → ℂˣ
  source : ∀ f r, M'.orbital (p f) r = (weight r : ℂ) * M.orbital f (row r)
  target : ∀ g r, Y'.stable (T.pull g) r = (weight r : ℂ) * Y.stable g (row r)

namespace HeckeDiagram

variable {ι κ τ : Type u} {A : Diagram.{w,u} F ι} {B : Diagram.{w,u} F κ}
  {J : Diagram.{w,u} F τ}

/-- Comparison data along the proper descendants of two sites. Only
ordinary operators, weights and orbital rows are compared here. -/
inductive Change (D : HeckeDiagram A) (E : HeckeDiagram B) (t : ℝ) :
    ∀ i j, HeckeTwist (D.X i) (E.X j) → Prop where
  | step {i j} {T : HeckeTwist (D.X i) (E.X j)}
      (spectral : T.Spectral (D.C i) (E.C j) t)
      (classes : ProperClass (A.site i).S ≃ ProperClass (B.site j).S)
      (coeff : ∀ c, (B.site j).S.iota (classes c).val = (A.site i).S.iota c.val)
      (lower : ∀ c, HeckeTwist (D.X (A.next i c)) (E.X (B.next j (classes c))))
      (rows : ∀ c, HeckeRows (D.M i c) (E.M j (classes c)) T.pull (lower c))
      (children : ∀ c, Change D E t (A.next i c) (B.next j (classes c)) (lower c)) :
      Change D E t i j T

variable (D : HeckeDiagram A) (E : HeckeDiagram B)

structure Transport (t : ℝ) (i : ι) (j : κ) (T : HeckeTwist (D.X i) (E.X j)) : Prop where
  invariant : ((E.C j).invariant t).comp T.pull = (D.C i).invariant t
  proper : ∀ f, B.proper j t ((E.C j).extend (T.pull f)) = A.proper i t ((D.C i).extend f)
  residual : (E.residual j t).comp T.pull = D.residual i t

/-- Two auxiliary groups for the same source, compared over a third. -/
structure Refinement (L : HeckeDiagram J) {X : HeckeStage F} {i : ι} {j : κ}
    (M : HeckeMatching X (D.X i)) (N : HeckeMatching X (E.X j)) where
  k : τ
  quasi : (J.site k).S.G.toMultipleGroup.IsQuasiSplit
  common : HeckeMatching X (L.X k)
  left : HeckeTwist (D.X i) (L.X k)
  right : HeckeTwist (E.X j) (L.X k)
  first : HeckeRows M common LinearMap.id left
  second : HeckeRows N common LinearMap.id right
  changeLeft : ∀ t, 0 ≤ t → Change D L t i k left
  changeRight : ∀ t, 0 ≤ t → Change E L t j k right

end HeckeDiagram

open HeckeDiagram

/-- Auxiliary transfer changes by the row scalar. The recursively stable
value on a matching test is independent of the chosen auxiliary datum. -/
def HeckeAuxiliaryStatement : Prop :=
  HeckeLevelsStatement → HeckeProperStatement.{w,u} → HeckeComponentStatement.{w} →
  HeckeTwistStatement.{w,w} →
  ∀ {F : Type} [Field F] [NumberField F],
  (∀ {X X' Y Y' : HeckeStage F} {M : HeckeMatching X Y} {M' : HeckeMatching X' Y'}
    {p : X.D.space →ₗ[ℂ] X'.D.space} {T : HeckeTwist Y Y'} (R : HeckeRows M M' p T),
    (∀ f g, M.Matches f g → M'.Matches (p f) (T.pull g)) ∧
    ∀ f r, M.orbital f (R.row r) ≠ 0 → R.weight r ≠ 1 →
      M'.orbital (p f) r ≠ M.orbital f (R.row r)) ∧
  ∀ {ι κ : Type u} {A : Diagram.{w,u} F ι} {B : Diagram.{w,u} F κ}
    (D : HeckeDiagram A) (E : HeckeDiagram B), D.Inputs → E.Inputs →
    (∀ t, 0 ≤ t → ∀ i j T, Change D E t i j T → Transport D E t i j T) ∧
    ∀ {τ : Type u} {J : Diagram.{w,u} F τ} (L : HeckeDiagram J), L.Inputs →
      ∀ {X : HeckeStage F} {i : ι} {j : κ}
        (M : HeckeMatching X (D.X i)) (N : HeckeMatching X (E.X j)),
        (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
        (B.site j).S.G.toMultipleGroup.IsQuasiSplit →
        Refinement D E L M N → ∀ t, 0 ≤ t → ∀ f g h, M.Matches f g → N.Matches f h →
          D.residual i t g = E.residual j t h

end Langlands.Stabilization.Global
