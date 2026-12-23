import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # Root and coroot transport by conjugation of the pinned torus -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

private local instance {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- A torus isomorphism induced by conjugation on separably closed points carries
the pinned root datum to any actual root datum of the target maximal torus. -/
def ConjugatingIsoRootsStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (d : GaloisPinningData F K G) (T : CommGroupScheme (Spec (CommRingCat.of F)))
      (i : T.toGrp ⟶ G), IsMaximalTorus i →
    ∀ (h : affinePoints G (CommAlgCat.of F K))
      (e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T),
      IsConjugatingIso d i h e →
    ∀ (J : Type u) [Finite J]
      (P : RootDatum J (splitCharacters F K T)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))),
      IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map i) P →
      ∃ f : d.rootIndex ≃ J, ∀ j, transportedRoot d e j = P.root (f j) ∧
        d.toSplitPinning.rootDatum.coroot j ≫ e.hom = P.coroot (f j)

end Langlands.Endoscopy.TransferFactor
