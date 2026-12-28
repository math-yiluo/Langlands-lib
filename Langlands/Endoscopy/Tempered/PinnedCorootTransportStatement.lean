import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRoots
import Langlands.Endoscopy.TransferFactor.ScRootPullback
import Langlands.GroupScheme.Reductive.SplitKillingForm

/-! # Transport of pinned coroot vectors through the derived cover -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open AlgebraicFundamentalGroup GroupScheme.Lie GroupScheme.SplitKillingForm
open scoped _root_.CategoryTheory.MonObj

universe u

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxHeartbeats 1800000 in
/-- Conjugate the pinned coroots to the preimage torus, then map them into the
ambient group. This preserves the lengths measured with the pulled back form. -/
def PinnedCorootTransportStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ (a : Choice F G) [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom]
      (d : GaloisPinningData F K a.cover)
      (h : affinePoints a.cover (CommAlgCat.of F K))
      (e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus),
      IsConjugatingIso d a.scInclusion h e →
      ∀ {I : Type u} [Finite I] (P : RootDatum I (splitCharacters F K a.torus) (a.lattice K)),
        IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
          ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P →
        let A := GroupScheme.baseChange (algebraBaseMap F K)
        let π := targetMapLinear (A.map (a.covering ≫ a.derivedInclusion)) K
        let p := d.toSplitPinning
        let X := fun j => corootVector p.inclusion (p.rootDatum.coroot j)
        let Y := fun i => corootVector
          (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
          (A.map a.inclusion) (P.coroot i)
        ∃ f : d.rootIndex ≃ I,
          (∀ j, transportedRoot d e j = characterLattice.precompose
            ((CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus) (P.root (f j))) ∧
          (∀ j, π (adjoint (A.obj a.cover) K
            ((A.obj a.cover).constantPoint ((basePoints F K a.cover).symm h) _) (X j)) = Y (f j)) ∧
          ∀ B : LinearMap.BilinForm K (Additive (lieKernel (A.obj G) K)),
            (∀ (g : AffinePoints (A.obj G) K) x y,
              B (adjoint (A.obj G) K g x) (adjoint (A.obj G) K g y) = B x y) →
            ∀ j, B (π (X j)) (π (X j)) = B (Y (f j)) (Y (f j))

end Langlands.Endoscopy.Tempered
