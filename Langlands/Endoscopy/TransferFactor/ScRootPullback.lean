import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # Roots and coroots of the preimage torus of the derived cover -/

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

/-- Pullback along the actual preimage torus map identifies the roots, and the
induced cocharacter map sends corresponding coroots to one another. -/
def ScRootPullbackStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom],
    IsConnectedReductive G →
    ∀ (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
      (I J : Type u) [Finite I] [Finite J]
      (P : RootDatum I (splitCharacters F K a.torus) (a.lattice K))
      (Q : RootDatum J (splitCharacters F K a.scTorus) (a.scLattice K)),
      IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P →
      IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map a.scInclusion) Q →
      ∃ e : I ≃ J, ∀ i,
        characterLattice.precompose
            ((CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus) (P.root i) =
          Q.root (e i) ∧ a.corootMap K (Q.coroot (e i)) = P.coroot i

end Langlands.Endoscopy.TransferFactor
