import Langlands.AlgebraicGeometry.CondensedQbarSpecializationUnit
import Langlands.AlgebraicGeometry.CondensedQbarFiberScalars
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Specialization of alternating forms with condensed coefficients -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse
open scoped CategoryTheory.Obj TensorProduct

namespace Langlands.AlgebraicGeometry

/-- A natural biadditive pairing of sections with values in the coefficient sheaf.
The tensor product is pointwise in abelian groups. -/
abbrev CondensedQbarPairing (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (M : Modules ℓ X) :=
  M.X.obj ⊗ M.X.obj ⟶ (coeff ℓ X).obj

/-- Alternation and compatibility in both variables with multiplication by
continuous coefficient functions with values in a finite intermediate field. -/
def IsAlternatingCoefficientPairing (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})
    (M : Modules ℓ X) (b : CondensedQbarPairing ℓ X M) : Prop :=
  (∀ (U : X.ProEt) (m : M.X.obj.obj (op U)), b.app (op U) (m ⊗ₜ[ℤ] m) = 0) ∧
  ∀ (a : PadicAlgCl.finiteIntermediateFieldValued ℓ X) (U : X.ProEt)
    (m n : M.X.obj.obj (op U)),
    let r := ((coefficientFunctionAction ℓ X a).app M).hom.hom.app (op U)
    let c := ((coefficientFunctionAction ℓ X a).app (Mod.regular (coeff ℓ X))).hom.hom.app (op U)
    b.app (op U) (r m ⊗ₜ[ℤ] n) = c (b.app (op U) (m ⊗ₜ[ℤ] n)) ∧
    b.app (op U) (m ⊗ₜ[ℤ] r n) = c (b.app (op U) (m ⊗ₜ[ℤ] n))

/-- The value of the germ of a coefficient section in canonical coordinates. -/
def coefficientGermValue (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (x : X)
    (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
    (r : (coeff ℓ X).obj.obj (op U)) : PadicAlgCl ℓ :=
  fiberRegularCoordinates ℓ X x
    (condensedQbarGerm ℓ X x (Mod.regular (coeff ℓ X)) U a r)

/-- The form on the geometric fibre evaluates on a pair of germs as the
germ of the value on their common neighbourhood. -/
def IsGeometricFiberPairing (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (M : Modules ℓ X)
    (b : CondensedQbarPairing ℓ X M) (x : X)
    (B : LinearMap.BilinForm (PadicAlgCl ℓ) ((fiber ℓ X x).obj M)) : Prop :=
  ∀ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
    (m n : M.X.obj.obj (op U)),
    B (condensedQbarGerm ℓ X x M U a m) (condensedQbarGerm ℓ X x M U a n) =
      coefficientGermValue ℓ X x U a (b.app (op U) (m ⊗ₜ[ℤ] n))

/-- An alternating coefficient pairing gives a unique form on every geometric
fibre. The forms are alternating and every linear transport of germs preserves them. -/
def CondensedQbarPairingStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (M : Modules ℓ X) (b : CondensedQbarPairing ℓ X M), IsAlternatingCoefficientPairing ℓ X M b →
    (∀ x : X, ∃! B, IsGeometricFiberPairing ℓ X M b x B) ∧
    (∀ (x : X) B, IsGeometricFiberPairing ℓ X M b x B → B.IsAlt) ∧
    ∀ (s t : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
      (α : fiber ℓ X t ⟶ fiber ℓ X s), TransportsGeometricGerms ℓ X s t f α →
      ∀ B C, IsGeometricFiberPairing ℓ X M b s B → IsGeometricFiberPairing ℓ X M b t C →
      ∀ v w : (fiber ℓ X t).obj M, B (α.app M v) (α.app M w) = C v w

end Langlands.AlgebraicGeometry
