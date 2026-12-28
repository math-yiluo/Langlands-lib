import Langlands.Stabilization.Global.DihedralClass
import Langlands.Stabilization.Global.HeckeSimpleForms
import Langlands.Stabilization.Global.JointTensor

/-! # The split dihedral comparison on individual local constituents -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Analysis.OperatorIdeals
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum
universe w u k z

namespace Dihedral
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  {E : Type} {B : HeckeSystem X E} {e : E} {c : Class X}

/-- Type (a) support on the active data, tested on nonzero class forms. -/
def Pair.SoleFibre (P : Pair B e c) (T : B.Classes) (S : Finset (FinitePlace F)) : Prop :=
  e ∈ B.active S ∧
  (∀ a, (B.M e).T.Related a c → (∃ h, T e h a ≠ 0) → a = P.first ∨ a = P.second) ∧
  ∀ d ∈ B.active S, d ≠ e → ∀ a, (B.M d).T.Related a c → ∀ h, T d h a = 0

namespace PacketTest
variable {S : Finset (FinitePlace F)} {f : X.Level S} (R : PacketTest.{k,z} X S f)

abbrev Labels := ∀ v, R.label v
abbrev Tests := ∀ v : R.places, X.D.localTests R.σ v.val

def localTrace (v : R.places) (a : R.label v) (h : X.D.localTests R.σ v.val) : ℂ :=
  operatorTrace ((R.rep v a).act h)

def productTrace (a : R.Labels) (h : R.Tests) : ℂ := ∏ v, R.localTrace v (a v) (h v)

def globalSign (a : R.Labels) : ℂ := ∏ v, R.sign v (a v)

/-- Interpolate the individual characters on the given local test spaces. -/
def Separates : Prop :=
  ∀ v a, ∃ h, ∀ b, R.localTrace v b h = if b = a then 1 else 0

/-- Expansion on the whole product space with an unspecified multiplicity. -/
def Presents (I : X.U.ClassParts X.D) (c : Class X) (m : R.Labels → ℕ) : Prop :=
  ∀ (h : R.Tests) (u : X.Level S), u.val = R.product.tensor h →
    I (includeLevel u) c = ∑ b, (m b : ℂ) * R.productTrace b h

end PacketTest

/-- On a product separating the tuple `a`, the torus contribution is
compared with twice its global sign, and the stable value with one half. -/
def Pair.Check (P : Pair B e c) (I A : X.U.ClassParts X.D) (T : B.Classes)
    {S : Finset (FinitePlace F)} {f : X.Level S} (R : PacketTest.{k,z} X S f) (a : R.Labels) : Prop :=
  ∃ (h : R.Tests) (u : X.Level S) (g : B.Tests),
    u.val = R.product.tensor h ∧ (∀ b, R.productTrace b h = if b = a then 1 else 0) ∧
    (∀ d, (B.M d).Matches (includeLevel u) (g d)) ∧
    let x := I (includeLevel u) c
    let y := A (includeLevel u) c
    let t := T e (g e) P.first + T e (g e) P.second
    x - y = t / 4 ∧
    x - (R.multiplicity a : ℂ) = (y - 1 / 2) + (t - 2 * R.globalSign a) / 4 ∧
    ∀ m, R.Presents I c m → x = (m a : ℂ) ∧
      (t = 2 * R.globalSign a → (m a = R.multiplicity a ↔ y = 1 / 2))

end Dihedral

open Dihedral HeckeDiagram in
/-- Extract the invariant, stable and torus classes of the ordinary recursion
and check the type (a) multiplicity formula on separating product tests. -/
def DihedralComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{w,u} F Idx}
    (D : HeckeDiagram A) (H : D.Inputs) (i : Idx), (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    ∀ t : ℝ, 0 ≤ t →
    let X := D.X i
    let B := D.proper i
    let I := invariantClasses H i t
    ∃ (V : X.U.LevelParts X.D) (W : X.U.ClassParts X.D) (U : B.Levels) (T : B.Classes),
      Expands X.V ((D.C i).invariant t) (D.R i t) I ∧
      X.StableExpansion (D.residual i t) V W ∧
      (∀ d, (B.Y d).StableExpansion (D.lower i t d) (U d) (T d)) ∧
      B.ClassIdentity id (I - W) T ∧
      ∀ {e : ProperClass (A.site i).S} {c : Dihedral.Class X} (P : Pair B e c)
        {S : Finset (FinitePlace F)}, X.V ⊆ S → P.SoleFibre T S →
        ∀ {f : X.Level S} (R : PacketTest.{k,z} X S f), R.Separates →
          B.iota e = 1 / 4 ∧ ∀ a, P.Check I W T R a

end Langlands.Stabilization.Global
