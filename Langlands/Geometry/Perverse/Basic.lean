import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import WeilConjectures.AlgebraicGeometry.CondensedQbarCoefficientConstruction
import WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory

/-! # Middle perversity for constructible pro-étale complexes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

/-- The condensed algebraic closure of the coefficient field pulled back to `X`. -/
abbrev coeff := ProEtale.condensedRingObj (Profinite.padicAlgClRingObj ℓ) X

/-- Module objects on the pro-étale site of `X`. -/
abbrev Modules := Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (coeff ℓ X)

/-- Bounded complexes with constructible cohomology, with ambient derived morphisms. -/
abbrev Db := ProEtale.BoundedConstructible (coeff ℓ X)

local instance (priority := 30000) adicDerived {Y : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

/-- Ordinary cohomology sheaf in degree `i`. -/
def ordinary (i : ℤ) : Db ℓ X ⥤ Modules ℓ X :=
  (ProEtale.boundedConstructible (coeff ℓ X)).ι ⋙ DerivedCategory.homologyFunctor _ i

/-- Fibre of the ordinary cohomology sheaf at the algebraic closure of `κ(x)`. -/
def stalk (x : X) (i : ℤ) : Db ℓ X ⥤ ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  ordinary ℓ X i ⋙ ProEtale.CondensedQbarGeometricEvaluation.fiber ℓ X x

/-- The nonpositive condition shifted to degree `n`. Each nonzero degree `i` fibre
requires `i + dim(closure {x}) ≤ n`. -/
def le (n : ℤ) : ObjectProperty (Db ℓ X) := fun K ↦
  ∀ (x : X) (i : ℤ), ¬ IsZero ((stalk ℓ X x i).obj K) →
    i ≤ n ∧ topologicalKrullDim (closure ({x} : Set X)) ≤ ((n - i).toNat : ℕ∞)

/-- The nonnegative condition shifted to degree `n`, given by the right orthogonal. -/
def ge (n : ℤ) : ObjectProperty (Db ℓ X) := fun K ↦
  ∀ A : Db ℓ X, le ℓ X (n - 1) A → ∀ f : A ⟶ K, f = 0

/-- Both middle perverse bounds in degree zero. -/
def heart : ObjectProperty (Db ℓ X) := le ℓ X 0 ⊓ ge ℓ X 0

/-- Perverse objects with all their derived morphisms. -/
abbrev Heart := (heart ℓ X).FullSubcategory

/-- A finite field or an algebraic closure of a finite field. -/
def IsFiniteOrGeometric (F : Type u) [Field F] : Prop :=
  Finite F ∨ ∃ (k : Type u) (_ : Field k) (_ : Finite k) (_ : Algebra k F), IsAlgClosure k F

/-- The middle truncation triangle at each cut on a finite-type scheme. -/
def MiddleTruncationStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a],
  ∀ (K : Db ℓ X) (n : ℤ), ∃ (A B : Db ℓ X), le ℓ X n A ∧ ge ℓ X (n + 1) B ∧
    ∃ (f : A.obj ⟶ K.obj) (g : K.obj ⟶ B.obj) (h : B.obj ⟶ A.obj⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang _

end Langlands.Geometry.Perverse
