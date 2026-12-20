import Langlands.Geometry.Perverse.SimpleSupport
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Algebra.Category.ModuleCat.Free

/-! # Generic rank in the middle heart -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Ordinary cohomology in degree `-d` evaluated at a geometric generic point. -/
def genericFiber (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [IrreducibleSpace X] (d : ℕ) :
    Heart ℓ X ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ) :=
  (heart ℓ X).ι ⋙ stalk ℓ X (genericPoint X) (-(d : ℤ))

instance (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [IrreducibleSpace X] (d : ℕ) :
    (genericFiber ℓ X d).PreservesZeroMorphisms := by
  unfold genericFiber stalk ordinary
  infer_instance

/-- Generic rank for an irreducible scheme of dimension `d`. -/
def genericRank (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} [IrreducibleSpace X] (d : ℕ)
    (K : Heart ℓ X) : ℕ := Module.finrank (PadicAlgCl ℓ) ((genericFiber ℓ X d).obj K)

/-- The geometric generic fibre is exact and finite-dimensional. Its rank is
additive and detects vanishing on a nonempty open. -/
def GenericRankStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [AlgebraicGeometry.IsReduced X] [IrreducibleSpace X]
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (d : ℕ), topologicalKrullDim X = (d : ℕ∞) →
    (∀ K : Heart ℓ X, FiniteDimensional (PadicAlgCl ℓ) ((genericFiber ℓ X d).obj K) ∧
      (genericRank ℓ d K = 0 ↔ ∃ U : X.Opens, Nonempty U ∧ IsZero ((pull ℓ U.ι).obj K.obj))) ∧
    ∀ S : ShortComplex (Heart ℓ X), S.ShortExact →
      (S.map (genericFiber ℓ X d)).ShortExact ∧
      genericRank ℓ d S.X₂ = genericRank ℓ d S.X₁ + genericRank ℓ d S.X₃

end Langlands.Geometry.Perverse
