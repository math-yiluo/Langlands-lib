import Langlands.Endoscopy.MW.EndoscopicFixed

/-! # The algebraic twist at a rational endoscopic point -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison
universe u

namespace EndoscopicSpace
variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {p : SplitPinning (baseChanged F k G)} {α : G ≅ G} (S : EndoscopicSpace p α H)

/-- The algebraic twist in the left chart at a fixed point. Its base change is
specified on every representative, and its point actions recover both adjoints. -/
def AtPoint (x : S.Fixed) (β : H ≅ H) : Prop :=
  (∀ g e, S.pair g e = x.val →
    (baseChange (baseMap F k)).mapIso β = (baseChanged F k H).innerIso g) ∧
  spaceTwist k β = S.space.ad x.val ∧
  (∀ σ g, S.descent σ (S.space.chart x.val g) =
    S.space.chart x.val (rationalConjugate F k H σ g)) ∧
  ∀ T, S.Restricts T → T.ad x = rationalPoints.mapEquiv β

end EndoscopicSpace

/-- A fixed point supplies an actual ground-field automorphism of the target
whose geometric extension is the inner twist in the contracted product. -/
def EndoscopicTwistStatement : Prop :=
  ∀ {F k : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k] [IsGalois F k]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [Smooth (baseChanged F k H).X.hom]
    {p : SplitPinning (baseChanged F k G)} {α : G ≅ G} (S : EndoscopicSpace p α H)
    {ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H)},
    S.IsInduced ξ → ∀ x : S.Fixed, (∃ T, S.Restricts T) ∧ ∃! β, S.AtPoint x β

end Langlands.Endoscopy.MW
