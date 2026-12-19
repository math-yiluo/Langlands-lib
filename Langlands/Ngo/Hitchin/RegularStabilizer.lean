import Langlands.Ngo.Hitchin.TwistedStabilizer

/-! # Regular stabilizer evaluations and twists by line bundles -/

noncomputable section
set_option autoImplicit false
universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.StabilizerEvaluation

variable {Y : Scheme.{u}} {C V : Over Y} {G : GroupScheme Y}
  {b : SchemeAction G V} {χ : V ⟶ C} {J : GroupScheme C.left}

/-- On every test landing in `U`, the evaluation identifies the parameter group
with the entire stabilizer of the field. -/
def IsRegularOn (A : StabilizerEvaluation b χ J) (U : V.left.Opens) : Prop :=
  ∀ {W : Over Y} (x : W ⟶ V), Set.range x.left ⊆ U →
  ∀ (c : W ⟶ C) (hc : c = x ≫ χ) (g : W ⟶ G.X), b.act g x = x →
    ∃! j : Over.mk c.left ⟶ J.X, A.eval x c hc j = g

theorem IsRegularOn.injective {A : StabilizerEvaluation b χ J} {U : V.left.Opens}
    (h : A.IsRegularOn U) {W : Over Y} {x : W ⟶ V} (hx : Set.range x.left ⊆ U)
    (c : W ⟶ C) (hc : c = x ≫ χ) : Function.Injective (A.eval x c hc) := by
  intro i j hij
  exact (h x hx c hc _ (A.fixed x c hc j)).unique hij rfl

/-- The regular isomorphism of group schemes gives regular evaluation.
Regular evaluation persists on the twisted open for compatible dilations. -/
def RegularStabilizerStatement : Prop :=
  (∀ {Y : Scheme.{u}} {C V : Over Y} {G : GroupScheme Y} {b : SchemeAction G V}
    {χ : V ⟶ C} {ε : C ⟶ V} {U : V.left.Opens}
    {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
    (hf : IsEquivariantExtension b χ ε f), IsIso ((baseChange U.ι).map f) →
      (ofSection hf).IsRegularOn U) ∧
  (∀ {Y : Scheme.{u}} {C V : Over Y} {G : GroupScheme Y} {b : SchemeAction G V}
    {χ : V ⟶ C} {J : GroupScheme C.left} {U : V.left.Opens}
    {α : Dilation V} {δ : Dilation C} {σ : Dilation ((Over.map C.hom).obj J.X)}
    {D : LineBundle Y} {A : StabilizerEvaluation b χ J}, A.IsRegularOn U → α.Stable U →
    ∀ (h : GroupDilation J δ σ) (E : LineTwist σ D) (T : LineTwist δ D)
    (H : A.Compatible α σ) (u : α.Equivariant δ χ) (B : LineTwist α D) (hb : α.Commutes b),
      (A.twist h E T H u B hb).IsRegularOn (B.twistOpen U))

end Langlands.Ngo.Hitchin.StabilizerEvaluation
