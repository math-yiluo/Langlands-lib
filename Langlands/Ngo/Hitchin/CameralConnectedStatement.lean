import Langlands.Ngo.Hitchin.Curve
import Langlands.Ngo.Hitchin.SplitCameral
import Langlands.Ngo.Hitchin.ToralLineTwist

/-! # Connectedness of the two geometric cameral covers -/

universe u v w z

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Hitchin

/-- Connectedness also holds after passage to a connected finite étale
cover equipped with an outer frame. -/
def CameralConnectedStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (D : LineBundle X.left), 2 * (Curve.genus X : ℤ) < Curve.degree X D →
    ∀ {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
      {I : Type w} [Finite I] {N : Type z} [AddCommGroup N] [Module.Free ℤ N]
      [Module.Finite ℤ N] (P : RootDatum I M N) [P.IsReduced] (b : P.Base),
      GoodCharacteristic k b →
    ∀ {Θ : Type v} [Group Θ] [Finite Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
      {A : ToralTwist X.hom ρ act} {δ : ToralDilation k P} (E : A.Dilation δ)
      (R : Over X.left) [IsFinite R.hom] [Etale R.hom] [ConnectedSpace R.left],
      Nonempty (ρ.F.obj (op R)) →
    ∀ a : Parameter X (E.twistedBase D) (Over.mk (𝟙 (Spec (.of k)))),
      letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
      IsLocalRing.closedPoint k ∈ genericallyRegular X (E.twistedRegular D) a →
      ConnectedSpace (cameralCover X (E.twistedCover D) a).left ∧
      ConnectedSpace (splitCameralCover X R (E.twistedCover D) a).left

end Langlands.Ngo.Hitchin
