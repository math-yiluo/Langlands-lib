import Langlands.Ngo.Hitchin.Curve
import Langlands.Ngo.Hitchin.LineTwistProperty
import Langlands.Ngo.Hitchin.PointEvaluation
import Langlands.Ngo.Hitchin.SmoothCameral

/-! # The good geometric open of the Hitchin base -/

universe u v w z

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

/-- The locus of generically regular parameters with smooth cameral
curve is nonempty under the degree bound of §4.7. -/
def SmoothCameralNonemptyStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (D : LineBundle X.left), 2 * (Curve.genus X : ℤ) < Curve.degree X D →
    ∀ {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
      {I : Type w} [Finite I] {N : Type z} [AddCommGroup N] [Module.Free ℤ N]
      [Module.Finite ℤ N] (P : RootDatum I M N) [P.IsReduced] (b : P.Base),
      GoodCharacteristic k b →
    ∀ {Θ : Type v} [Group Θ] [Finite Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
      {A : ToralTwist X.hom ρ act} {δ : ToralDilation k P} (E : A.Dilation δ),
      HasSplitPresentation D (E.twistedBase D) →
    ∀ (B : Over (Spec (.of k))) [IsLocallyNoetherian B.left]
      (e : (schemeYoneda (Spec (.of k))).obj B ≅ base X (E.twistedBase D)),
      letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
      ∃ _ : IsFinite (E.twistedCover D).left,
        ∃ t : B.left, t ∈ genericallyRegular X (E.twistedRegular D) (evaluation X e) ∧
          t ∈ smoothCameralOpen X (E.twistedCover D) (evaluation X e)

end Langlands.Ngo.Hitchin
