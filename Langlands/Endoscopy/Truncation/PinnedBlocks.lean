import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.Dynamic.GeneralLinear
import Langlands.GroupScheme.GeneralLinearContragredient
import Langlands.Endoscopy.TwistedAubert.GLChain

/-! # The pinned inverse transpose on standard block subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.GeneralLinear TwistedAubert Aubert.ActualCutComplex

universe u

variable {R : CommRingCat.{u}} {n : ℕ}

/-- The split pinned involution of AGIKMS §1.4, in global sections on all test
schemes and in coefficient coordinates on affine tests. -/
structure IsPinned (e : groupScheme (Fin n) R ≅ groupScheme (Fin n) R) : Prop where
  square : e.hom ≫ e.hom = 𝟙 _
  entry : ∀ (T : Over (Spec R)) (x : T ⟶ (groupScheme (Fin n) R).X) (i j : Fin n),
    (pointsEquiv (Fin n) R T (x ≫ e.hom.hom.hom)).val i j =
      (-1) ^ i.val * ((pointsEquiv (Fin n) R T x)⁻¹).val j.rev i.rev * (-1) ^ j.val
  affine : ∀ (S : CommAlgCat.{u} R) (x : (algSpec R).obj (op S) ⟶ (groupScheme (Fin n) R).X)
    (i j : Fin n), (affinePointsEquiv (Fin n) R S (x ≫ e.hom.hom.hom)).val i j =
      (-1) ^ i.val * ((affinePointsEquiv (Fin n) R S x)⁻¹).val j.rev i.rev * (-1) ^ j.val

/-- Reversal of standard parabolics, Levi subgroups and radicals as subgroup functors. -/
structure ReversesBlocks (e : groupScheme (Fin n) R ≅ groupScheme (Fin n) R) : Prop where
  parabolic : ∀ s : Cuts n, (blockShapeParabolic (shape (reflect s)) R).comap e.hom =
    blockShapeParabolic (shape s) R
  levi : ∀ s : Cuts n, (blockShapeLevi (shape (reflect s)) R).comap e.hom =
    blockShapeLevi (shape s) R
  radical : ∀ s : Cuts n, (blockShapeUnipotent (shape (reflect s)) R).comap e.hom =
    blockShapeUnipotent (shape s) R

/-- The signed inverse transpose exists over any base ring and carries each
standard block subgroup to the subgroup indexed by the reversed cuts. -/
def PinnedBlocksStatement : Prop :=
  ∀ (R : CommRingCat.{u}) (n : ℕ), ∃ e : groupScheme (Fin n) R ≅ groupScheme (Fin n) R,
    IsPinned e ∧ ReversesBlocks e

end Langlands.Endoscopy.Truncation
