import Langlands.Ngo.Hitchin.PointEvaluation
import Langlands.Ngo.Hitchin.ToralLineTwist
import Langlands.Ngo.GoodCharacteristic

/-! # Geometry of the toral bundle at a mark -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

universe u v w z

namespace Langlands.Ngo.Hitchin

/-- The toral Lie bundle twisted by a line admits a split presentation.
The regular open of the associated Chevalley bundle meets every fibre. -/
def ToralSpacePresentationStatement : Prop :=
  ∀ (k : Type u) [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {I : Type w} [Finite I] {N : Type z} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (R : RootDatum I M N) [R.IsReduced] (b : R.Base), GoodCharacteristic k b →
    ∀ {S : Scheme.{u}} (f : S ⟶ Spec (CommRingCat.of k))
      {Θ : Type v} [Group Θ] [Finite Θ] {ρ : EtaleRightTorsor S Θ} {α : Θ →* R.Aut}
      {A : ToralTwist f ρ α} {d : ToralDilation k R} (E : A.Dilation d)
      (P : Over S) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom],
      Nonempty (ρ.F.obj (op P)) →
    ∀ D : LineBundle S,
      HasSplitPresentation D (E.twistedSpace D) ∧
      Surjective ((E.twistedRegular D).ι ≫ (E.twistedBase D).hom)

end Langlands.Ngo.Hitchin
