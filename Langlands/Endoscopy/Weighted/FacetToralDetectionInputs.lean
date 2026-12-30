import Langlands.Endoscopy.Weighted.FacetRootSlopes
import Langlands.Endoscopy.Weighted.FacetToralApartment

/-! # Components, bracket inequalities and volume for a geometric filtration -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard SubsystemMotion
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Integral toral containment separates the toral and individual root
components of the pulled-back filtration. The toral component has its
original integral structure at every depth. -/
def FacetToralComponentsStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R U : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {W : Words U}, C.NormalizedBy W →
  ∀ (v : ToralPoint D ℚ) (z : GeometricLie.Points (SeparableClosure F) C.G),
    (∀ X : ToralPoint D (SeparableClosure F),
      (∀ χ, 0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (X χ)) →
        C.splitBound v 0 (adjoint C.G (SeparableClosure F) z (C.expand (X, 0)))) →
    ∀ (d : ℚ) (Y : Additive (lieKernel C.G (SeparableClosure F))),
      C.splitBound v d (adjoint C.G (SeparableClosure F) z Y) ↔
        (∀ χ, ((d : ℝ) : WithTop ℝ) ≤ LocalField.algebraicExtensionAddValuation F
          (SeparableClosure F) ((C.expand.symm Y).1 χ)) ∧
        ∀ a : R, C.splitBound v d
          ((C.expand.symm Y).2 a • adjoint C.G (SeparableClosure F) z (C.root a))

/-- The root depths of a normalized filtration in diagonal form satisfy
the inequalities for opposite roots and root sums. -/
def FacetRootDepthRelationsStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R U : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {W : Words U}, C.NormalizedBy W →
  ∀ (v : ToralPoint D ℚ) (z : GeometricLie.Points (SeparableClosure F) C.G) (q : R → ℚ),
    (∀ (d : ℚ) (Y : Additive (lieKernel C.G (SeparableClosure F))),
      C.splitBound v d (adjoint C.G (SeparableClosure F) z Y) ↔ rootBound C q d Y) →
    (∀ a b : R, D.datum.root b = -D.datum.root a → q a + q b ≤ 0) ∧
    ∀ a b c : R, D.datum.root c = D.datum.root a + D.datum.root b → q a + q b ≤ q c

/-- A one-sided comparison of the two filtrations bounds the total root depth. -/
def FacetRootDepthSumStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} [Fintype R] {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} (v : ToralPoint D ℚ) (z : GeometricLie.Points (SeparableClosure F) C.G)
    (q : R → ℚ),
    (∀ (d : ℚ) (Y : Additive (lieKernel C.G (SeparableClosure F))),
      C.splitBound v d (adjoint C.G (SeparableClosure F) z Y) → rootBound C q d Y) →
    0 ≤ ∑ a : R, q a

/-- These three properties suffice to recognize an apartment filtration. -/
def FacetToralDetectionReductionStatement : Prop :=
  FacetToralComponentsStatement.{i,x,y,r,u} →
  FacetRootDepthRelationsStatement.{i,x,y,r,u} →
  FacetRootDepthSumStatement.{i,x,y,r,u} →
  FacetToralDetectionStatement.{i,x,y,r,u}

end Langlands.Endoscopy.Weighted.Facet
