import Langlands.Endoscopy.MW.EndoscopicSpace

/-! # Descent of the two actions to the rational endoscopic space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Endoscopy.MW
open scoped CategoryTheory.MonObj
open GaloisPointComparison
universe u

namespace EndoscopicSpace
variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {p : SplitPinning (baseChanged F k G)} {α : G ≅ G}
  {H : GroupScheme (Spec (CommRingCat.of F))} (S : EndoscopicSpace p α H)

/-- The rational actions, adjoints and conjugation recover their geometric
counterparts after extending the group coordinate. -/
def Restricts (T : TwistedSpace (rationalPoints H) S.Fixed) : Prop :=
  ∀ (x : S.Fixed) (h : rationalPoints H),
    (T.left h x).val = S.space.left (rationalExtend F k H h) x.val ∧
    (T.right x h).val = S.space.right x.val (rationalExtend F k H h) ∧
    rationalExtend F k H (T.ad x h) = S.space.ad x.val (rationalExtend F k H h) ∧
    (T.conj h x).val = S.space.conj (rationalExtend F k H h) x.val

end EndoscopicSpace

/-- The rational endoscopic space is either empty or a bitorsor under the
rational target group with both actions induced by the geometric ones. -/
def EndoscopicFixedStatement : Prop :=
  ∀ {F k : Type u} [Field F] [Field k] [Algebra F k] [IsGalois F k]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {p : SplitPinning (baseChanged F k G)} {α : G ≅ G}
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    (S : EndoscopicSpace p α H)
    {ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H)},
    S.IsInduced ξ → (Nonempty S.Fixed ↔ ∃ T, S.Restricts T)

end Langlands.Endoscopy.MW
