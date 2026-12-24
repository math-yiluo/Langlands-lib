import Langlands.Endoscopy.Weighted.FacetCellCovering

/-! # Normalizer representatives of cell targets and their transfer between fields -/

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

namespace Chart

/-- The rational point normalizes the rational points of a maximal split torus
whose geometric points lie in the chart torus (an element of `N_{d,F}` in
Waldspurger C, §3.8). -/
def NormalizesSplitTorus {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
    [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} (C : Chart R P) (g : rationalPoints C.G) : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom T.toGrp.X.hom)
      (a : T.toGrp ⟶ C.G),
    IsMaximalSplitTorus a ∧
    (∀ s : GeometricLie.Points (SeparableClosure F) T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b) ∧
    g ∈ Subgroup.normalizer ((rationalPoints.map a).range : Set (rationalPoints C.G))

end Chart

/-- One field: a realization of a cell target is carried, by a rational point
`l·b` of the parabolic, to the target of a realization by an element
normalizing the maximal split torus of the chart apartment (the double cosets
`Q_d n_F G_{d,v}` of Waldspurger C, Lemma 3.11, with `n_F ∈ N_{d,F} ∩ K_d`). -/
def NormalizerRealizationStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t₀ : Transport R₀ k} {t : Transport R k} {v₀ v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    t.Invariant e → t.Position v₀ → t.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y₀ : Inherited t₀ S W v₀ e P}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}
      (J : Y.Parabolic T q) (U : Y.At Z) (i : U.Inclusion U₀)
      (c : CellTarget t t₀ v) (n : rationalPoints Y.C.G), c.Realizes i n →
    ∃ (c' : CellTarget t t₀ v) (m : rationalPoints Y.C.G),
      c'.Realizes i m ∧ Y.C.NormalizesSplitTorus m ∧
        ∃ l b, Y.C.Carries c.target c'.target (rationalPoints.map J.l l * J.unipotent b)

/-- Two fields: a cell target realized in `F` by an element normalizing the
maximal split torus of the chart apartment is realized, with the same target
and grade maps, by such an element in `F'` (the map `n ↦ n_F` of
Waldspurger C, Proposition 3.8 and §3.9, with diagram 3.9(4)). -/
def NormalizerTransferStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t₀ : Transport R₀ k} {t : Transport R k} {v₀ v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    t.Invariant e → t.Position v₀ → t.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀}
      (U : Y.At Z) (U' : Y'.At Z) (i : U.Inclusion U₀) (i' : U'.Inclusion U₀')
      (c : CellTarget t t₀ v) (m : rationalPoints Y.C.G),
      c.Realizes i m → Y.C.NormalizesSplitTorus m →
      ∃ m' : rationalPoints Y'.C.G, c.Realizes i' m' ∧ Y'.C.NormalizesSplitTorus m'

end Langlands.Endoscopy.Weighted.Facet
