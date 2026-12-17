import Langlands.GroupScheme.AffinePoints
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Counting residue points for the ambient Haar normalization -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme.Lie

universe u

variable {k : Type u} [Field k] [Fintype k] (K : Type u) [Field K] [Algebra k K]
  (G : GroupScheme (Spec (CommRingCat.of k)))

/-- The residue Frobenius on geometric points. -/
def residueFrob : AffinePoints G K →* AffinePoints G K :=
  affineMap G (FiniteField.frobeniusAlgHom k K)

/-- The geometric point map of the central product over the residue field. -/
structure ResidueIsogeny (Z H : GroupScheme (Spec (CommRingCat.of k))) where
  product : AffinePoints Z K × AffinePoints H K →* AffinePoints G K
  onto : Function.Surjective product
  finiteKer : Finite product.ker
  equivariant : ∀ z h, residueFrob K G (product (z, h)) =
    product (residueFrob K Z z, residueFrob K H h)

/-- A Frobenius-equivariant geometric isogeny preserves the number of rational points. -/
def ResidueCountStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Fintype k] [Field K] [Algebra k K] [IsAlgClosed K]
    (G Z H : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [IsAffineHom Z.X.hom] [IsAffineHom H.X.hom]
    [Smooth Z.X.hom] [ConnectedSpace Z.X.left] [Smooth H.X.hom] [ConnectedSpace H.X.left],
    ResidueIsogeny K G Z H →
      Nat.card (AffinePoints G k) = Nat.card (AffinePoints Z k) * Nat.card (AffinePoints H k)

end Langlands.Endoscopy.Weighted.CentralProjection
