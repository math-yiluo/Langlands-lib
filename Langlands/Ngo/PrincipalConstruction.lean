import Langlands.Ngo.PrincipalTriple
import Langlands.GroupScheme.Lie.CocharacterGrading

/-! # Opposite simple vectors and construction of a homogeneous principal triple -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The sum of all positive coroots in the cocharacter lattice of the actual torus. -/
def principalCocharacter : cocharacterLattice p.torus :=
  letI := Fintype.ofFinite p.rootIndex
  ∑ a : p.rootIndex, if 0 < p.base.height a then p.rootDatum.coroot a else 0

/-- The tangent in the ambient group of the sum of the positive coroots. -/
def principalH : Additive (lieKernel G k) :=
  Lie.cocharacterLieVector (CommGroupScheme.groupHom (principalCocharacter p) ≫ p.inclusion)

/-- Normalize an opposite simple vector against the given pinned vector. -/
def PrincipalRootBracketStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), (2 : k) ≠ 0 →
    ∀ a : p.base.support, ∃ y ∈ weightSpace p.inclusion (-p.rootDatum.root a),
      ⁅p.pinning.rootVector a, y⁆ = Lie.cocharacterLieVector
        (CommGroupScheme.groupHom (p.rootDatum.coroot a) ≫ p.inclusion)

/-- Construction before the uniqueness and semisimplicity arguments. -/
def PrincipalConstructionStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    (IsEmpty p.rootIndex ∨ (2 : k) ≠ 0) →
    (∀ a : p.rootIndex, latticePairing p.torus (p.rootDatum.root a) (principalCocharacter p) =
      2 * p.base.height a) ∧
    (∀ (n : ℤ) (x : Additive (lieKernel G k)), x ∈ principalGrade p n →
      ⁅principalH p, x⁆ = (2 * (n : k)) • x) ∧
    ∃ f ∈ principalGrade p (-1), IsPrincipalTriple p (principalH p) f

end Langlands.Ngo
