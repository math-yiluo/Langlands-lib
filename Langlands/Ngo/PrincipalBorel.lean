import Langlands.Ngo.PrincipalTriple
import Langlands.GroupScheme.Reductive.SplitBorelCell
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.Rational.SemistandardIntersection

/-! # The Borel containing the positive simple root spaces -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

/-- The positive parabolic, using the sign for which simple roots have positive weight. -/
abbrev principalBorel : GroupScheme (Spec (CommRingCat.of k)) :=
  Dynamic.Affine.parabolicScheme p.positiveGm

/-- The inclusion of the positive parabolic. -/
def principalBorelHom : principalBorel p ⟶ G :=
  Dynamic.Affine.parabolicHom p.positiveGm

/-- The tangent of the positive parabolic inside the ambient Lie algebra. -/
def principalBorelLie : Submodule k (Additive (lieKernel G k)) :=
  (SubgroupFunctor.range (principalBorelHom p)).lie k

/-- The tangent of the positive unipotent subgroup inside the ambient Lie algebra. -/
def principalUnipotentLie : Submodule k (Additive (lieKernel G k)) :=
  (SubgroupFunctor.range p.positiveUnipotentHom).lie k

/-- The geometric Borel and its unipotent radical realize exactly the nonnegative
and positive degrees. The torus and positive subgroup inclusions factor in the group. -/
def PrincipalBorelIdentificationStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    IsGeometricBorelSubgroup (principalBorelHom p) ∧
    IsBorelPair (principalBorelHom p) p.inclusion ∧
    (∃ r : p.positiveUnipotent ⟶ principalBorel p,
      r ≫ principalBorelHom p = p.positiveUnipotentHom ∧
      IsUnipotentRadical r ∧ IsGeometricUnipotentRadical r) ∧
    principalBorelLie p = (⨆ n : ℕ, principalGrade p n) ∧
    principalUnipotentLie p = (⨆ n : ℕ, principalGrade p (n + 1)) ∧
    (∀ a : p.base.support, p.pinning.rootVector a ∈ principalUnipotentLie p) ∧
    principalPlus p ∈ principalUnipotentLie p

end Langlands.Ngo
