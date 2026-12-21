import Langlands.Endoscopy.Weighted.FacetParabolic

/-! # Expansion of one translated parabolic integral in two fields -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

namespace Realization

variable {D : BasedDatum.{i,x,y}} {R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v v' : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words R}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Realization t S W v₀ e P} {Z : Residual t v} {Z' : Residual t v'}

/-- A representative in the special compact moves the compact open and
the inflated test to those at the indicated second position. -/
structure At.Moves (U : Y.At Z) (U' : Y.At Z') (n : rationalPoints Y.C.G)
    (φ : t.grade v d → ℂ) (ψ : t.grade v' d → ℂ) : Prop where
  integral : n ∈ Y.base.model.integralPoints
  group (g : rationalPoints Y.C.G) : g ∈ U'.compact.K ↔ n⁻¹ * g * n ∈ U.compact.K
  test (X : RationalLie.Space Y.C.G) :
    Y.f.inflate (U'.compact.range_eq d) ψ X =
      Y.f.inflate (U.compact.range_eq d) φ (n⁻¹ • X)

private local instance pt {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    MeasurableSpace (rationalPoints G) := borel _

/-- The local realization of the right hand side is fixed before the
regular element and the measures. The ambient term has coefficient `c`. -/
def Parabolic.Expands (J : Y.Parabolic T q) (U : Y.At Z) (n : rationalPoints Y.C.G)
    (χ : t.flat e T → ℂ) (φ : t.grade v d → ℂ) (c : ℂ) {b : ℕ}
    (a : Fin b → Correction t S) : Prop :=
  ∃ L : ∀ j, Y.Lower (a j),
    ∀ z : RationalLie.Space Y.M.G, Y.M.RegularIn R z →
    ∀ (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
        (rationalPoints.map Y.i).range)
      (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z))
      (hL : J.centralizer z ≤ (rationalPoints.map J.j).range)
      (mL : OrbitMeasure J.model (J.point z))
      (du : Measure (rationalPoints J.U)) [du.IsHaarMeasure],
    ∃ (h : ∀ j, stabilizer (rationalPoints (L j).L.G) (Lie.targetMapLinear (L j).j F z) ≤
        (rationalPoints.map (L j).j).range)
      (m' : ∀ j, OrbitMeasure (L j).model (Lie.targetMapLinear (L j).j F z)),
    J.integral z hL mL du U n χ φ =
      c * U.value z hz m φ + ∑ j, (a j).coefficient * (L j).value z (h j) (m' j)

end Realization

/-- One summand for one parabolic and one normalizer representative.
The descent stops at the Levi of that parabolic. -/
def ParabolicExpansionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words R} {t : Transport R k}
    {v₀ v v' : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v → t.Position v' →
    Finite (t.grade v d) → Finite (t.grade v' d) →
    ∀ {Y : Realization t S W v₀ e P} {Y' : Realization t S W v₀ e P'}
      {Z : Residual t v} {Z' : Residual t v'}
      (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
      (U : Y.At Z) (U' : Y'.At Z) (D₁ : Y.At Z') (D₂ : Y'.At Z')
      (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G)
      (φ : t.grade v d → ℂ) (ψ : t.grade v' d → ℂ),
    U.Moves D₁ n φ ψ → U'.Moves D₂ n' φ ψ →
    ∀ χ : t.flat e T → ℂ,
    ∃ (c : ℂ) (b : ℕ) (a : Fin b → Correction t S),
      (T ≠ R → c = 0) ∧ (∀ j, (a j).roots ⊆ T) ∧
      J.Expands U n χ φ c a ∧ J'.Expands U' n' χ φ c a

end Langlands.Endoscopy.Weighted.Facet
