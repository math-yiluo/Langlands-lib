import Langlands.AbelianScheme.ChevalleyRankSemicontinuity

/-! # The effect of a smooth affine change of presentation on Chevalley ranks -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin

/-- The rank correction for forgetting a frame. For a smooth affine
homomorphism of relative dimension `r` between smooth commutative groups over
an algebraically closed field, the abelian ranks agree and the affine rank of
the source exceeds that of the target by `r`. -/
def FramingRankStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (F P : CommGroupScheme (Spec (.of k))),
    Smooth F.X.hom → Smooth P.X.hom → ∀ (f : F.toGrp ⟶ P.toGrp) (r : ℕ),
    IsAffineHom f.hom.hom.left → SmoothOfRelativeDimension r f.hom.hom.left →
    ∀ (b s a d : ℕ), HasChevalleyRanks F b s → HasChevalleyRanks P a d →
      b = a ∧ s = r + d

end Langlands.Ngo.Hitchin
