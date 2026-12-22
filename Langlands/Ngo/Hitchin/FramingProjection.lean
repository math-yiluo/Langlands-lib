import Langlands.Ngo.Hitchin.PicardReductionCover

/-! # Forgetting a frame at a mark where the comparison is invertible -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- The geometry of the projection from framed to unframed classes follows from
local constancy of sections of a comparison group agreeing at the mark. -/
def FramingProjectionStatement : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [IsAlgClosed Ω]
    (X : Over (Spec (.of k))) {C : Over X.left}
    (J₀ : CommGroupScheme C.left) [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]
    {t : Spec (.of Ω) ⟶ Spec (.of k)} (p : Parameter X C (Over.mk t))
    (x : Over.mk t ⟶ X) (K : CommGroupScheme (family X (Over.mk t)).left)
    (j : centralizer X J₀ p ⟶ K),
    IsIso ((CommGroupScheme.baseChange (mark X x)).map j) →
    HasLocallyConstantSections (Over.mk (projection X (Over.mk t))) K →
    ∀ (P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t)))
        (centralizer X J₀ p)) (E : RigidifiedRepresentation X J₀ p x),
      HasFramingProjection X J₀ p x P E

end Langlands.Ngo.Hitchin
