import Langlands.Endoscopy.Weighted.FacetInheritedParabolic

/-! # Full fixers in the Levi of a parabolic at a position -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Ngo.Nonstandard

universe i x y r u w

/-- For a parabolic of an inherited realization and a position `v` of its
transport, an element of the Levi fixes `v` for the Levi's chart exactly when
its image fixes `v` for the chart of the group. -/
def LeviFixesStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v →
    ∀ {Y : Inherited t S W v₀ e P} (J : Y.Parabolic T q) (x : rationalPoints J.L.G),
      J.L.Fixes v x ↔ Y.C.Fixes v (rationalPoints.map J.l x)

end Langlands.Endoscopy.Weighted.Facet
