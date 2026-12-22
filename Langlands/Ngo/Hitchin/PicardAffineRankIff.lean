import Langlands.Ngo.Hitchin.PicardAffineRank

/-! # The global defect and the affine rank of the unframed Picard group -/

noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

/-- The comparison with the stack kernel detects the affine rank even when
the rank is witnessed by a different unframed Picard representation. -/
def PicardAffineRankIffStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
    (J : CommGroupScheme X.left) [IsAffineHom J.X.hom] [Smooth J.X.hom]
    (K : CommGroupScheme X.left) (j : J ⟶ K) (P : UnframedPicardRepresentation X J)
    (Q : UnframedPicardRepresentation X K) (R : PicardKernelRepresentation X j),
    PicardKernelComparison X j P Q R → ∀ d : ℕ, HasGlobalDefect X j d ↔ HasPicardAffineRank X J d

end Langlands.Ngo.Hitchin
