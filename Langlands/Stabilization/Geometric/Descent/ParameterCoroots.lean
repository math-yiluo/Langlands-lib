import Langlands.Stabilization.Geometric.Descent.ParameterRoots
import Langlands.GroupScheme.Reductive.RootDatumSubgroupCoroots
import Langlands.GroupScheme.Torus.WeylImageFinite
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.SubgroupBaseChange

/-! # The connected centralizer coroots in the ambient datum -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.DualRealization

private theorem coroot_subset {k : Type} [Field k]
    {H J : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [IsAffineHom J.X.hom] [Smooth H.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (hs : IsSplitTorus T.toGrp)
    (j : T.toGrp ⟶ H) (hj : IsClosedSubgroup j) (j' : T.toGrp ⟶ J)
    (i : J ⟶ H) (hi : IsClosedSubgroup i) (hcomp : j' ≫ i = j)
    {U V : Type} {P : RootDatum U (characterLattice T) (cocharacterLattice T)}
    {Q : RootDatum V (characterLattice T) (cocharacterLattice T)}
    (hP : IsRootDatumOf j P) (hQ : IsRootDatumOf j' Q) :
    Set.range Q.coroot ⊆ Set.range P.coroot := by
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Finite (weylImage j) := splitTorusWeylImageFinite k H T hs j hj
  have : IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have hr := roots_subset_comp i j'
  rw [hcomp] at hr
  let e := hP.sameTorusSubgroupEmbedding j j' i hcomp hQ hr
  rintro _ ⟨l, rfl⟩
  exact ⟨e.index l, e.coroot_eq l⟩

variable {F : Type} [Field F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  {i : I ⟶ G} {L R : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  [IsSeparated G.X.hom]
local notation "K" => AlgebraicClosure F
local notation "GC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "bI" => EllipticPresentation.centralizerChoice E hi hI

/-- Geometric coroots on the torus in the coordinates of a dual model. -/
def modelCoroots (M : DualModel F G L) (a : Choice F G) : Set (a.lattice K) :=
  {ν | IsDualRoot a L (M.embed a) ν}

/-- The root embedding for the common torus in the two original groups
 preserves coroots, hence so does the comparison in dual coordinates. -/
theorem EllipticPresentation.modelCoroots_le (M : DualModel F G L) (N : DualModel F I R) :
    modelCoroots N (bI) ⊆ modelCoroots M E.choice := by
  obtain ⟨hG, J, _, P, hP, _, he⟩ := (M.isDual E.choice).2.2.2.2.1
  obtain ⟨hC, J', _, Q, hQ, _, he'⟩ := (N.isDual (bI)).2.2.2.2.1
  have := hG.isAffineHom
  have := hG.smooth
  have := hC.isAffineHom
  obtain ⟨_, _, hb, hbc⟩ := G.pointCentralizer_isClosedRepresentable x
  have hcomp : (GC).map (E.toCentralizer hi) ≫ (GC).map i = (GC).map E.choice.inclusion := by
    rw [← CategoryTheory.Functor.map_comp, E.toCentralizer_comp]
  rw [show modelCoroots N (bI) = Set.range Q.coroot from he'.symm,
    show modelCoroots M E.choice = Set.range P.coroot from he.symm]
  exact coroot_subset (k := K) (H := (GC).obj G) (J := (GC).obj I)
    (T := (TC).obj E.choice.torus) (isSplitTorus_algebraicClosure _ E.choice.isMaximal.1)
    ((GC).map E.choice.inclusion) (IsClosedSubgroup.baseChange _ E.choice.isMaximal.2.1)
    ((GC).map (E.toCentralizer hi)) ((GC).map i)
    (IsClosedSubgroup.baseChange _ (hi.isClosedSubgroup hb hbc)) hcomp hP hQ

variable [NumberField F] {M : DualModel F G L} {N : DualModel F I R}
  {A : GaloisEllipticTriple F L} {B : GaloisEllipticTriple F R}
  {s t : centreRep (Elliptic.torusAction E.choice)}

/-- The full coroot intersection on the original torus, before constructing
 any morphism between the geometric endoscopic groups. -/
theorem TorusMatch.intersection (m : TorusMatch M E.choice A) (n : TorusMatch N (bI) B)
    (hs : Realizes (bI) N s B.toGaloisEllipticDatum)
    (ht : Realizes E.choice M t A.toGaloisEllipticDatum)
    (hz : ∃ z, t = s + (E.descendantInTorus hi hI).hom z) :
    n.coroots = m.coroots ∩ modelCoroots N (bI) :=
  m.coroots_inter n hs ht hz (fun _ hν =>
    EllipticPresentation.modelCoroots_le (E := E) (hi := hi) (hI := hI) M N hν)

end Langlands.Stabilization.Geometric.Descent.Parameter
