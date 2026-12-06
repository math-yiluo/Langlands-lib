import Langlands.Geometry.Building.DescentTowerComparisons
import Langlands.Geometry.Building.TowerPinnedApartmentFixedness
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Centralizer tori in a common splitting field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
  {j : T.toGrp ⟶ G} {j' : T'.toGrp ⟶ H}

/-- Inverting the based isomorphisms reverses the inclusion square. -/
theorem torusTransport_inverse_square (q : T ≅ T') (f : G ≅ H)
    (h : j ≫ f.hom = CommGroupScheme.groupHom q.hom ≫ j') :
    j' ≫ f.inv = CommGroupScheme.groupHom q.inv ≫ j := by
  have hl := congrArg (fun z => CommGroupScheme.groupHom q.inv ≫ z ≫ f.inv) h
  simp only [← Category.assoc] at hl
  have hl' : CommGroupScheme.groupHom q.inv ≫ j =
      (CommGroupScheme.groupHom q.inv ≫ CommGroupScheme.groupHom q.hom) ≫ j' ≫ f.inv := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hl
  have hq : CommGroupScheme.groupHom q.inv ≫ CommGroupScheme.groupHom q.hom = 𝟙 T'.toGrp :=
    congrArg Additive.toMul q.inv_hom_id
  rw [hq, Category.id_comp] at hl'
  exact hl'.symm

/-- A commuting based square carries a split maximal torus to a split
maximal torus. -/
theorem splitMaximalTorus_transport (q : T ≅ T') (f : G ≅ H)
    (h : j ≫ f.hom = CommGroupScheme.groupHom q.hom ≫ j')
    (hs : IsSplitTorus T.toGrp) (hm : IsMaximalTorus j) :
    IsSplitTorus T'.toGrp ∧ IsMaximalTorus j' := by
  let e := CommGroupScheme.groupIso q
  exact ⟨IsSplitTorus.of_iso e.symm hs,
    (IsMaximalTorus.iso_comp_iff e j').mp (h ▸ hm.comp_iso f)⟩

/-- Independent representatives of the same centralizer torus carry the
canonical inclusion-preserving isomorphism. -/
def centralizerRepresentativeIso {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : S.toGrp ⟶ G) {j' : T'.toGrp ⟶ G}
    (hj : (torusCentralizer i).IsRepresentedBy j)
    (hj' : (torusCentralizer i).IsRepresentedBy j') : T ≅ T' :=
  let e := hj.isoOfIsRepresentedBy hj'
  ⟨Additive.ofMul e.hom, Additive.ofMul e.inv,
    congrArg Additive.ofMul e.hom_inv_id, congrArg Additive.ofMul e.inv_hom_id⟩

theorem centralizerRepresentativeIso_comp {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : S.toGrp ⟶ G) {j' : T'.toGrp ⟶ G}
    (hj : (torusCentralizer i).IsRepresentedBy j) (hj' : (torusCentralizer i).IsRepresentedBy j') :
    CommGroupScheme.groupHom (centralizerRepresentativeIso i hj hj').hom ≫ j' = j :=
  hj.isoOfIsRepresentedBy_hom_comp hj'

/-- The factors through centralizers respect a based square. -/
theorem centralizerFactors_compare
    {S S' : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} {i' : S'.toGrp ⟶ H}
    (hj : (torusCentralizer i).IsRepresentedBy j) (hj' : (torusCentralizer i').IsRepresentedBy j')
    (e : S ≅ S') (f : G ≅ H) (q : T ≅ T')
    (hi : i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ i')
    (h : j ≫ f.hom = CommGroupScheme.groupHom q.hom ≫ j') :
    (Additive.ofMul (torusCentralizerFactor i hj) : S ⟶ T) ≫ q.hom =
      e.hom ≫ (Additive.ofMul (torusCentralizerFactor i' hj') : S' ⟶ T') := by
  apply congrArg Additive.ofMul
  apply hj'.hom_ext
  change (torusCentralizerFactor i hj ≫ CommGroupScheme.groupHom q.hom) ≫ j' =
    (CommGroupScheme.groupHom e.hom ≫ torusCentralizerFactor i' hj') ≫ j'
  rw [Category.assoc, Category.assoc, ← h, ← Category.assoc, torusCentralizerFactor_comp,
    torusCentralizerFactor_comp, hi]

/-- A base-changed torus represents the centralizer of the indicated largest
split subtorus. Its canonical factor is the indicated inclusion. -/
theorem baseChange_represents_with_factor
    {F : Type u} [Field F] [Algebra k F]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} (hi : IsSplitTorus S.toGrp)
    (hj : (torusCentralizer i).IsRepresentedBy j)
    {U : CommGroupScheme (Spec (CommRingCat.of F))}
    {iF : U.toGrp ⟶ baseChanged k F G}
    (a : U.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k F)).obj T).toGrp)
    (ha : IsLargestSplitSubtorus a)
    (h : a ≫ (GroupScheme.baseChange (algebraBaseMap k F)).map j = iF) :
    ∃ hjF : (torusCentralizer iF).IsRepresentedBy ((GroupScheme.baseChange (algebraBaseMap k F)).map j),
      torusCentralizerFactor iF hjF = a := by
  have hr : (torusCentralizer (torusCentralizerFactor i hj ≫ j)).IsRepresentedBy j := by
    rw [torusCentralizerFactor_comp]
    exact hj
  let hjF := h ▸ ha.torusCentralizer_baseChange_isRepresentedBy hi
    (torusCentralizerFactor i hj) j hr
  exact ⟨hjF, hjF.hom_ext ((torusCentralizerFactor_comp iF hjF).trans h.symm)⟩

/-- Further base change of a split maximal torus in a connected reductive
group remains split maximal. -/
theorem splitMaximalTorus_baseChange (F : Type u) [Field F] [Algebra k F]
    (hG : IsConnectedReductive G) (hs : IsSplitTorus T.toGrp) (hm : IsMaximalTorus j) :
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k F)).obj T).toGrp ∧
      IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k F)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap k F)).map j) :=
  ⟨hs.baseChange _, isMaximalTorus_baseChange_of_torusCentralizer_eq F hs.isTorus hm.2.1
    (maximalTorusCentralizer k G hG T j hm)⟩

set_option maxHeartbeats 450000 in
/-- Split maximality after base change through one field implies split
maximality after the direct extension to the same upper field. -/
theorem splitMaximalTorus_direct
    (F E : Type u) [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E]
    (hG : IsConnectedReductive (baseChanged k F G))
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k F)).obj T).toGrp)
    (hm : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k F)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap k F)).map j)) :
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k E)).obj T).toGrp ∧
      IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k E)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap k E)).map j) := by
  let T_F := (CommGroupScheme.baseChange (algebraBaseMap k F)).obj T
  let T_FE := (CommGroupScheme.baseChange (algebraBaseMap F E)).obj T_F
  let T_E := (CommGroupScheme.baseChange (algebraBaseMap k E)).obj T
  let G_F := baseChanged k F G
  let G_FE := baseChanged F E G_F
  let G_E := baseChanged k E G
  let j_F : T_F.toGrp ⟶ G_F := (GroupScheme.baseChange (algebraBaseMap k F)).map j
  let j_FE : T_FE.toGrp ⟶ G_FE := (GroupScheme.baseChange (algebraBaseMap F E)).map j_F
  let j_E : T_E.toGrp ⟶ G_E := (GroupScheme.baseChange (algebraBaseMap k E)).map j
  obtain ⟨hs', hm'⟩ := @splitMaximalTorus_baseChange F _ G_F T_F j_F E _ _ hG hs hm
  let q := torusTowerIso k F E T
  let f := (towerBaseChangeIso k F E G).symm
  have h := @torusTransport_inverse_square E _ G_E G_FE T_E T_FE j_E j_FE q f
    (towerBaseChangeIso_square k F E j)
  exact @splitMaximalTorus_transport E _ G_FE G_E T_FE T_E j_FE j_E q.symm f.symm h hs' hm'

set_option maxHeartbeats 450000 in
/-- The normalized lift may use any prescribed split apartment at the
normalized extension valuation. -/
theorem IntegerValuationBuildingData.exists_normalizedCentralizerLift
    {E : Type u} [Field E] [Algebra k E] [FiniteDimensional k E] [IsGalois k E]
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom]
    {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
    (hT : IsTorus T.toGrp) (hj : (torusCentralizer B.i).IsRepresentedBy j) (hjc : IsClosedSubgroup j)
    [hm : Mono ((GroupScheme.baseChange (algebraBaseMap k E)).map j).hom.hom.left]
    {w : Valuation E (WithZero (Multiplicative ℤ))} (hw : henselianExtensionValuation hv hH E = w)
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k E)).obj T).toGrp)
    (A : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k E)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap k E)).map j) (IntegerValuation.order w)) :
    ∃ M : B.ReducedBuilding ↪ A.ReducedBuilding,
      IsGaloisScalarExtension E w j B (Additive.ofMul (torusCentralizerFactor B.i hj)) A
        (henselianRamificationIndex hv hH E) M := by
  subst w
  let P := B.centralizerCompatiblePinning hT hj hjc hs
  obtain ⟨M, hM, _⟩ := B.existsUnique_pinnedGaloisBuildingExtension hv hH P hj hjc A
  exact ⟨⟨M, hM.1⟩, hM.2⟩

end Langlands.Geometry.Building
