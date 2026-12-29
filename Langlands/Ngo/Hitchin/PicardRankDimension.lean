import Langlands.Ngo.Hitchin.PicardAffineRank

/-! # Abelian dimension of a Picard group and its presentations -/

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin

/-- Read the abelian dimension on a smooth group mapping to a model of
the sheaf of classes by a smooth affine homomorphism. The relative
dimension `r` accounts for the choice of a framing. -/
def PicardRankDimensionStatement : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (X : Over (Spec (.of Ω)))
    (J : CommGroupScheme X.left) [IsAffineHom J.X.hom] [Smooth J.X.hom]
    (δ : ℕ), HasPicardAffineRank X J δ →
  ∀ (P : UnframedPicardRepresentation X J)
    (F : CommGroupScheme (Spec (.of Ω))) (f : F.toGrp ⟶ P.group.toGrp) (d r : ℕ),
    SmoothOfRelativeDimension d F.X.hom → IsAffineHom f.hom.hom.left →
    SmoothOfRelativeDimension r f.hom.hom.left →
    ∃ a : ℕ, a + δ + r = d ∧ HasChevalleyRanks P.group a δ ∧
      ∀ b t : ℕ, HasChevalleyRanks F b t ↔ b = a ∧ t = r + δ

end Langlands.Ngo.Hitchin
