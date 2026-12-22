import Langlands.Endoscopy.Weighted.FacetCellExpansion

/-! # The mass of the Levi part of a position compact over two fields -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v v' : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v} {Z' : Residual t v'}

namespace Inherited.Parabolic

omit [FiniteDimensional ℝ V] in
/-- A representative moving the position `U` to `U'` moves the Levi part of the compact. -/
theorem leviMass_moves (J : Y.Parabolic T q) {U : Y.At Z} {U' : Y.At Z'}
    {n : rationalPoints Y.C.G} {φ : t.grade v d → ℂ} {ψ : t.grade v' d → ℂ}
    (hn : U.Moves U' n φ ψ) : J.leviMass U n = J.leviMass U' 1 := by
  simp only [leviMass, inv_one, one_mul, mul_one, hn.group]

end Inherited.Parabolic

/-- **The Levi part of a position compact has the same mass over two fields.** Let `U`, `U'` be
positions of two realizations over local fields `F`, `F'` with the same residue field at the
same residual, and `J`, `J'` rational parabolics with the same roots. The mass of
`L(F) ∩ K_U` for the Haar measure of the Levi `L` of `J` normalized by its integral model is
that of `L'(F') ∩ K_{U'}`. In Waldspurger 2009, §6.9, (14), this mass is the factor
`mes(R'_{d'} ∩ Ad(n'_F)(G'_{d',v'}))` of the constant `c(n')`; as in Lemma 5.4, it depends
only on the common data over the residue field. -/
def LeviMassStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Z : Residual t v} (U : Y.At Z) (U' : Y'.At Z)
      (J : Y.Parabolic T q) (J' : Y'.Parabolic T q),
    J.leviMass U 1 = J'.leviMass U' 1

end Langlands.Endoscopy.Weighted.Facet
