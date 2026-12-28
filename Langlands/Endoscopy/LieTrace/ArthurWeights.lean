import Langlands.TraceFormula.Local.ArthurWeighted

/-! # One- and two-variable weights for the Lie algebra trace formula -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted
open Langlands.TraceFormula.Local GMFamily Classical
open scoped _root_.CategoryTheory.MonObj SimultaneousTransfer.PointInstances

universe u w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}
  (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)

/-- The projected Iwasawa height viewed in the Levi space, extended by zero
away from chambers. -/
def chamberHeight (g : rationalPoints G) (P : Finset E) : a :=
  if h : P ∈ parabolics R a then Submodule.inclusion inf_le_left (A.height ⟨P, h⟩ g)
  else 0

/-- The first argument contributes with a minus sign at the opposite chamber. -/
def pairHeight (x y : rationalPoints G) (P : Finset E) : a :=
  chamberHeight A y P - chamberHeight A x (P.image Neg.neg)

/-- The weight of the single weighted orbital integral. -/
def arthurOne (g : rationalPoints G) : ℂ :=
  twistedWeight R a (chamberHeight A g)

/-- The weight of the two-variable geometric term. -/
def arthurTwo (x y : rationalPoints G) : ℂ :=
  twistedWeight R a (pairHeight A x y)

/-- Positivity of the negative heights, the family property, and invariance of
the weights under independent left translations by the Levi. -/
def ArthurWeightsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a) (x y : rationalPoints G),
    let i := (A.parabolic A.base).chart.i
    IsPositiveOrthogonalSet R a (-(chamberHeight A x)) ∧
    IsPositiveOrthogonalSet R a (-(pairHeight A x y)) ∧
    IsFamily R a (heightFamily a (chamberHeight A x)) ∧
    IsFamily R a (heightFamily a (pairHeight A x y)) ∧
    (∀ m : rationalPoints M, arthurOne A (i m * x) = arthurOne A x) ∧
    ∀ m n : rationalPoints M, arthurTwo A (i m * x) (i n * y) = arthurTwo A x y

end Langlands.Endoscopy.LieTrace
