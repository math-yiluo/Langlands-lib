import Langlands.Endoscopy.Weighted.KostantLevi
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange
import Langlands.GroupScheme.Reductive.PinningBaseChange
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction
import Langlands.GroupScheme.Torus.WeylGroupSchemeFibreCardinality

/-! # Transporting a pinning through a square of fields -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ScalarPinning

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj TensorProduct

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

section Transport
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of K))}
  (q : SplitPinning H) (i : T.toGrp ⟶ G)
  (e : q.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap K L)).obj T)
  (f : H ≅ (GroupScheme.baseChange (algebraBaseMap K L)).obj G)
  (h : q.inclusion ≫ f.hom = CommGroupScheme.groupHom e.hom ≫
    (GroupScheme.baseChange (algebraBaseMap K L)).map i)

/-- Transport the given trivializations of the simple root lines across a
commuting pair of isomorphisms over the splitting field. -/
def transport : GaloisPinningData K L G where
  torus := T
  inclusion := i
  isConnectedReductive := IsConnectedReductive.of_iso f.symm q.isConnectedReductive
  isSplitTorus := IsSplitTorus.of_iso (CommGroupScheme.groupIso e).symm q.isSplitTorus
  isMaximalTorus := by
    apply IsMaximalTorus.of_eq_iso_comp_comp_iso q.isMaximalTorus
      (CommGroupScheme.groupIso e).symm f
    rw [h, ← Category.assoc]
    change _ = CommGroupScheme.groupHom (e.inv ≫ e.hom) ≫ _
    rw [Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  rootIndex := q.rootIndex
  rootDatum := torusTransportRootDatum e q.rootDatum
  isRootDatum := q.isRootDatum.torusTransport e f h
  isReduced := by
    have := q.isReduced
    exact torusTransportRootDatum_isReduced e q.rootDatum
  base := torusTransportBase e q.rootDatum q.base
  pinning := {
    trivialization := fun a =>
      (q.pinning.trivialization ((torusTransportSimpleEquiv e q.rootDatum q.base).symm a)).trans
        (weightSpaceTransportEquiv e f h (q.rootDatum.root a)) }

theorem transport_vector (a : q.base.support) :
    (transport q i e f h).pinning.rootVector (torusTransportSimpleEquiv e q.rootDatum q.base a) =
      Lie.targetMapLinear f.hom L (q.pinning.rootVector a) := rfl

end Transport

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  (K L : Type u) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [Algebra E L] [IsScalarTower F E L] [IsScalarTower F K L]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : GaloisPinningData F E G)

local notation "BK" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "BL" => GroupScheme.baseChange (algebraBaseMap K L)
local notation "BE" => GroupScheme.baseChange (algebraBaseMap F E)
local notation "BS" => GroupScheme.baseChange (algebraBaseMap E L)

/-- Comparison of the two iterated scalar extensions of the group. -/
def groupIso (G : GroupScheme (Spec (CommRingCat.of F))) :
    (BS).obj ((BE).obj G) ≅ (BL).obj ((BK).obj G) :=
  (groupTowerIso F E L G).symm ≪≫ groupTowerIso F K L G

/-- Comparison of the two iterated scalar extensions of the pinned torus. -/
def torusIso : (CommGroupScheme.baseChange (algebraBaseMap E L)).obj P.toSplitPinning.torus ≅
    (CommGroupScheme.baseChange (algebraBaseMap K L)).obj
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj P.torus) :=
  (torusTowerIso F E L P.torus).symm ≪≫ torusTowerIso F K L P.torus

theorem square :
    (BS).map ((BE).map P.inclusion) ≫ (groupIso (E := E) K L G).hom =
      CommGroupScheme.groupHom (torusIso K L P).hom ≫ (BL).map ((BK).map P.inclusion) := by
  change _ ≫ ((groupTowerIso F E L G).inv ≫ (groupTowerIso F K L G).hom) =
    ((groupTowerIso F E L P.torus.toGrp).inv ≫ (groupTowerIso F K L P.torus.toGrp).hom) ≫ _
  rw [baseChange_map_eq_groupTowerIso F E L, baseChange_map_eq_groupTowerIso F K L]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

variable [Algebra.IsAlgebraic E L]

/-- Pull a pinning up to the new splitting field and then identify the two
ways of extending the ground field. -/
def extend : GaloisPinningData K L ((BK).obj G) :=
  transport (K := K) (L := L) (G := (BK).obj G) (H := (BS).obj ((BE).obj G))
    (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj P.torus)
    (P.toSplitPinning.baseChange (F := L)) ((BK).map P.inclusion)
    (torusIso K L P) (groupIso (E := E) K L G) (square K L P)

/-- The simple roots retain their original indices. -/
def simple : P.base.support ≃ (extend K L P).base.support :=
  (P.toSplitPinning.baseChangeSimpleEquiv (F := L)).trans
    (torusTransportSimpleEquiv (torusIso K L P) (P.toSplitPinning.baseChangeRootDatum (F := L))
      (P.toSplitPinning.baseChangeBase (F := L)))

theorem simple_val (a : P.base.support) : (simple K L P a).val = a.val := rfl

set_option maxHeartbeats 180000 in
/-- Each chosen root vector is the image of the original vector. -/
theorem vector [LocallyOfFiniteType G.X.hom] (a : P.base.support) :
    (extend K L P).pinning.rootVector (simple K L P a) =
      Lie.targetMapLinear (groupIso (E := E) K L G).hom L
        (Lie.schemeScalarExtension (K := L) ((BE).obj G) (1 ⊗ₜ[E] P.pinning.rootVector a)) := by
  have hv := P.toSplitPinning.baseChange_rootVector (F := L) a
  have ht := transport_vector (K := K) (L := L) (G := (BK).obj G) (H := (BS).obj ((BE).obj G))
    (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj P.torus)
    (P.toSplitPinning.baseChange (F := L)) ((BK).map P.inclusion)
    (torusIso K L P) (groupIso (E := E) K L G) (square K L P)
    (P.toSplitPinning.baseChangeSimpleEquiv (F := L) a)
  exact ht.trans (congrArg (Lie.targetMapLinear (groupIso (E := E) K L G).hom L) hv)

set_option maxHeartbeats 200000

/-- Root datum equivalence on the full character and cocharacter lattices. -/
def datum : P.rootDatum.Equiv (extend K L P).rootDatum :=
  (torusTransportRootDatumEquiv (torusIso K L P)
    (P.toSplitPinning.baseChangeRootDatum (F := L))).comp
    (P.toSplitPinning.baseChangeRootDatumEquiv (F := L))

theorem weyl (h : IsUnit (Nat.card P.rootDatum.weylGroup : E)) :
    IsUnit (Nat.card (extend K L P).rootDatum.weylGroup : L) := by
  rw [← Nat.card_congr (rootDatumWeylGroupEquiv (datum K L P)).toEquiv]
  simpa only [map_natCast] using h.map (algebraMap E L)

variable {D : BasedDatum} {S : Set D.I} (A : LeviCoordinates P.toSplitPinning D S)

/-- Change Levi coordinates by an equivalence of the underlying root data. -/
def mapCoordinates {k k' : Type u} [Field k] [Field k']
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    {H' : GroupScheme (Spec (CommRingCat.of k'))} [IsAffineHom H'.X.hom]
    {p : SplitPinning H} {q : SplitPinning H'} (d : p.rootDatum.Equiv q.rootDatum)
    (A : LeviCoordinates p D S) : LeviCoordinates q D S where
  weight := A.weight.trans d.weightEquiv
  index := d.indexEquiv.symm.trans A.index
  root a := by
    change d.weightMap (A.weight (D.datum.root (A.index (d.indexEquiv.symm a)))) = _
    rw [A.root, RootPairing.Hom.root_weightMap_apply, Equiv.apply_symm_apply]
  pairing a χ := by
    have he := LinearMap.congr_fun (d.toHom.weight_coweight_transpose_apply _ _
      (q.rootDatum.coroot a)) (A.weight χ)
    change q.rootDatum.toLinearMap (d.weightMap (A.weight χ)) (q.rootDatum.coroot a) =
      p.rootDatum.toLinearMap (A.weight χ) (d.coweightMap (q.rootDatum.coroot a)) at he
    rw [RootPairing.Hom.coroot_coweightMap_apply] at he
    exact he.trans (A.pairing (d.indexEquiv.symm a) χ)

/-- The same root labels and the transported lattice identification. -/
def coordinates : LeviCoordinates (extend K L P).toSplitPinning D S :=
  mapCoordinates (p := P.toSplitPinning) (q := (extend K L P).toSplitPinning) (datum K L P) A

/-- On characters the map is scalar extension followed by precomposition
with the inverse of the torus comparison. -/
theorem weight (x : D.X) :
    (coordinates K L P A).weight x = (torusIso K L P).inv ≫
      characterLattice.baseChange (algebraBaseMap E L) P.toSplitPinning.torus (A.weight x) := rfl

end Langlands.Endoscopy.Weighted.ScalarPinning
