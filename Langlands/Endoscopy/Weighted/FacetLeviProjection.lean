import Langlands.Endoscopy.Weighted.FacetDoubleCosets

/-! # Levi components of parabolic elements in full fixers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- Full fixers of positions in the chart apartment are compatible with the
Levi projection of a parabolic: an element `l b` of the parabolic, with `l` in
the Levi and `b` in the unipotent radical, lies in the full fixer only if its
Levi component `l` does. This is the decomposition
`Q ∩ G_w = (L ∩ G_w)(U ∩ G_w)` used in Waldspurger C §5.3, before (3). -/
def ProjectionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t : Transport R k} {v₀ w' : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position w' →
    ∀ {Y : Inherited t S W v₀ e P} {Z' : Residual t w'} (J : Y.Parabolic T q) (D' : Y.At Z'),
    J.Projects D'

end Langlands.Endoscopy.Weighted.Facet
