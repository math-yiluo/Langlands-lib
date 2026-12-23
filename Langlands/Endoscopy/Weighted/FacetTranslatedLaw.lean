import Langlands.Endoscopy.Weighted.FacetTranslatedMean

/-! # Field independence of the translated joint height law -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w

/-- For matching data over two local fields, the joint law of the height of `n x`
and the permutation of an enclosing grade induced by `x`, for `x` in the compact
of a position, is the same in both fields. Here `n` and `n'` are integral and move
the position `v` to `v'` in the enclosing chart with the same grade maps. -/
def TranslatedLawStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t₀ : Transport R₀ k} {t : Transport R k} {v₀ v v' : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v → t₀.Position v' →
    Finite (t₀.grade v d) →
    t.Invariant e → t.Position v₀ → t.Position v → t.Position v' → Finite (t.grade v d) →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀}
      (U : Y.At Z) (U' : Y'.At Z) (i : U.Inclusion U₀) (i' : U'.Inclusion U₀'),
    Y₀.f.Restricts Y.f i.sub i.j → Y₀'.f.Restricts Y'.f i'.sub i'.j →
    ∀ (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
      (τ₀ : ∀ d, t₀.grade v d ≃+ t₀.grade v' d)
      (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G),
    n ∈ Y.base.model.integralPoints → n' ∈ Y'.base.model.integralPoints →
    Chart.GradedMotion Y₀.f v v' (rationalPoints.map i.j n) τ₀ →
    Chart.GradedMotion Y₀'.f v v' (rationalPoints.map i'.j n') τ₀ →
    ∀ H σ, J.translatedMass U i d n H σ = J'.translatedMass U' i' d n' H σ

end Langlands.Endoscopy.Weighted.Facet
