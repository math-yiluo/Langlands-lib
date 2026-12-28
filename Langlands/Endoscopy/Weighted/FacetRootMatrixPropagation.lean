import Langlands.Endoscopy.Weighted.FacetOriginModel
import Langlands.Endoscopy.Weighted.FacetSplitChartRelations

/-! # Simultaneous integral matrices for the root vectors of two charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois.Separable
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Two matrices arise by inclusion and residue from one integral matrix. -/
def CommonMatrix {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}
    (B : TameFrame A) {n : ℕ} (x : Matrix (Fin n) (Fin n) (SeparableClosure F)) (z : Matrix (Fin n) (Fin n) (AlgebraicClosure k)) :
    Prop :=
  ∃ m : Matrix (Fin n) (Fin n) (sepClosureIntegers F),
    m.map (algebraMap (sepClosureIntegers F) (SeparableClosure F)) = x ∧
    m.map B.integerResidue = z

/-- Common integral matrices on the simple roots and coroots propagate to all
roots when the negative simple lines have common matrix representatives. -/
def RootMatrixPropagationStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {S : SplitChart R k} {w : Words W} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → S.NormalizedBy w →
    ∀ {n : ℕ} (X : Additive (lieKernel C.G (SeparableClosure F)) →ₗ[SeparableClosure F]
        Matrix (Fin n) (Fin n) (SeparableClosure F))
      (Z : Additive (lieKernel S.G (AlgebraicClosure k)) →ₗ[AlgebraicClosure k]
        Matrix (Fin n) (Fin n) (AlgebraicClosure k)),
    Function.Injective Z →
    (∀ v w, X ⁅v, w⁆ = X v * X w - X w * X v) →
    (∀ v w, Z ⁅v, w⁆ = Z v * Z w - Z w * Z v) →
    (∀ a : R, CommonMatrix B (X (C.expand (toralCoroot (SeparableClosure F) a, 0)))
      (Z (S.expand (toralCoroot (AlgebraicClosure k) a, 0)))) →
    (∀ j : C.p.base.support, CommonMatrix B (X (C.root (C.L.index j.val)))
      (Z (S.root (C.L.index j.val)))) →
    (∀ (j : C.p.base.support) (b : R), D.datum.root b = -D.datum.root (C.L.index j.val) →
      ∃ (m : Matrix (Fin n) (Fin n) (sepClosureIntegers F)) (c : SeparableClosure F) (d : AlgebraicClosure k),
        X (C.root b) = c • m.map (algebraMap (sepClosureIntegers F) (SeparableClosure F)) ∧
        Z (S.root b) = d • m.map B.integerResidue) →
    ∀ a : R, CommonMatrix B (X (C.root a)) (Z (S.root a))

end Langlands.Endoscopy.Weighted.Facet
