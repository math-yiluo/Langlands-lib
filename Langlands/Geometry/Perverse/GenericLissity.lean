import Langlands.Geometry.Perverse.ImmersionSupport
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import WeilConjectures.ConstructibleSheaf.ProEtaleModule.LocallyFree

/-! # Simultaneous generic lissity of the cohomology sheaves -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- Lissity expressed as local freeness of every ordinary cohomology sheaf. -/
def LisseCohomology (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (K : Db ℓ X) : Prop :=
  ∀ q : ℤ, ProEtale.IsLocallyFree (coeff ℓ X) ((ordinary ℓ X q).obj K)

/-- Find a single smooth irreducible affine open on which all the cohomology
sheaves of a given bounded constructible complex are lisse. -/
def GenericLissityStatement : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (ℓ : ℕ) [Fact ℓ.Prime]
    (X : Scheme.{u}) [AlgebraicGeometry.IsReduced X] [Nonempty X]
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] (K : Db ℓ X),
  ∃ (U : X.Opens) (d : ℕ), IsAffineOpen U ∧ IrreducibleSpace U ∧
    SmoothOfRelativeDimension d (U.ι ≫ a) ∧ LisseCohomology ℓ ((pull ℓ U.ι).obj K)

end Langlands.Geometry.Perverse
