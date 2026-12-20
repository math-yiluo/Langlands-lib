import Langlands.Geometry.Perverse.LisseHeart
import Langlands.Geometry.Perverse.LisseRealization
import Langlands.Geometry.Perverse.ArithmeticWeights

/-! # Weil cohomology of a simple perverse sheaf on a smooth stratum -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Local irreducibility in the condensed model transfers to the adic model.
The Weil realization of a simple perverse sheaf with lisse cohomology on a
smooth irreducible affine of dimension `d` has a single irreducible lisse
cohomology sheaf, in degree `-d`. -/
def SimpleLisseRealizationStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    (∀ (Y : Scheme.{u}) (M : Modules ℓ Y), IrreducibleLisse ℓ M →
      IsIrreducibleAdicLocalSystem ((adicSheafEquivCondensedMod ℓ Y).inverse.obj M)) ∧
    ∀ (k : Type u) [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
      (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      [IsSeparated X.hom] [IsAffine X.left] [IrreducibleSpace X.left]
      (d : ℕ) [SmoothOfRelativeDimension d X.hom] (K : Heart ℓ X.left) [Simple K],
      LisseCohomology ℓ K.obj →
      let R := (weilRealization k ℓ X).obj K.obj
      ((WeilComplex.homologySheaf (-(d : ℤ))).obj R).IsIrreducibleLisse ∧
      ∀ i : ℤ, i ≠ -(d : ℤ) → IsZero ((WeilComplex.homologySheaf i).obj R)

end Langlands.Geometry.Perverse
