import Langlands.Endoscopy.GlobalPacket.Exhaustion.PrincipalMatching
import Langlands.Endoscopy.GlobalPacket.Exhaustion.JointComparison

/-! # Adjoin the principal class to a proper comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe e
namespace PrincipalMatching
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  (P : PrincipalMatching X) {E : Type e} (B : HeckeSystem X E)

/-- One self class of weight one, followed by the proper data with their
original embeddings, weights and active sets. -/
def system : HeckeSystem X (Unit ⊕ E) where
  Y := Sum.elim (fun _ => X) B.Y
  M
    | .inl _ => P.M
    | .inr j => B.M j
  iota := Sum.elim (fun _ => 1) B.iota
  active S := ({()} : Finset Unit).disjSum (B.active S)

/-- Put the stable class coefficients on the self summand. -/
def rows (A : X.U.ClassParts X.D) (C : B.Classes) : (P.system B).Classes
  | .inl _ => A
  | .inr j => C j

/-- Extend a proper lift by the given ambient test. -/
def extend (f : X.D.space) (y : B.Tests) : (P.system B).Tests
  | .inl _ => f
  | .inr j => y j

end PrincipalMatching

/-- Recover full comparison by adding back the stable expansion. -/
def PrincipalSystemStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F} (P : PrincipalMatching X)
    {E : Type e} (B : HeckeSystem X E), B.Admissible →
    (P.system B).Admissible ∧
    (∀ S (f : X.Level S) (y : B.Tests),
      (P.system B).Matching S f (P.extend B (includeLevel f) y) ↔ B.Matching S f y) ∧
    ∀ {Q : Type} (q : ↥(X.U.CA X.D) → Q) (I A : X.U.ClassParts X.D) (C : B.Classes),
      X.Stable A →
      ((P.system B).ClassIdentity q I (P.rows B A C) ↔ B.ClassIdentity q (I - A) C) ∧
      ∀ c S (f : X.D.space) (y : B.Tests),
        Selected.weighted q c (P.system B) (P.rows B A C) S (P.extend B f y) =
        X.component q A c f + Selected.weighted q c B C S y

end Langlands.Endoscopy.GlobalPacket.Exhaustion
