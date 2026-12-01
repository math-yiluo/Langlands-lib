import Langlands.Geometry.EtaleDerivedSections
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Topology.KrullDimension

/-! # Cohomological dimension of a scheme of finite type over a separably closed field

The bound `cd(X) ≤ 2 dim X` for the étale cohomology of a scheme `X` of finite type over a
separably closed field (SGA 4, Exp. X, Cor. 4.3; Milne, *Étale cohomology*, VI, Thm. 1.1),
stated for the Library's small-étale cohomology `EtaleDerivedSections.cohomology` with
coefficients in sheaves of modules killed by a nonzero integer.
See `EtaleCohomologicalDimensionStatement.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Geometry.EtaleDerivedSections

/-- **Cohomological dimension of a variety over a separably closed field** (SGA 4, Exp. X,
Cor. 4.3; Milne, *Étale cohomology*, VI, Thm. 1.1, printed p. 221): let `K` be a separably
closed field, `X` a scheme of finite type over `K` (a morphism `X ⟶ Spec K` locally of finite
type and quasi-compact) of dimension at most `d`, and `F` a sheaf of `R`-modules on the small
étale site of `X` killed by a nonzero integer `N`. Then `H^q(X_ét, F) = 0` for every `q > 2d`. -/
def TorsionCohomologicalDimensionStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsSepClosed K] (X : Scheme.{u}) (a : X ⟶ Spec (.of K))
    [LocallyOfFiniteType a] [QuasiCompact a] (d : ℕ),
    topologicalKrullDim X ≤ (d : WithBot ℕ∞) →
    ∀ (R : Type u) [CommRing R] (F : ModuleSheaf X R) (N : ℕ), N ≠ 0 →
      (N • 𝟙 F : F ⟶ F) = 0 →
      ∀ q : ℕ, 2 * d < q → Subsingleton ((cohomology X R q).obj F)

end Langlands.Geometry.EtaleDerivedSections
