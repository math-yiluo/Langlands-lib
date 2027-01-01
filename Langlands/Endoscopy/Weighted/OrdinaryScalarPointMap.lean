import Langlands.Endoscopy.Weighted.OrdinaryDerivedPointMap
import Langlands.GroupScheme.Rational.EvenChainFieldBaseChange
import Langlands.GroupScheme.Reductive.SemilinearPinning
import Langlands.GroupScheme.Reductive.StarActionFiniteStageTowerProjection
import Langlands.Endoscopy.Weighted.ScalarPinning
import Langlands.Endoscopy.TransferFactor.SplittingPoints

/-! # Root point maps along an isomorphism of coefficient fields -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.LinkedRootParametrization
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.RootPointMap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 10000

variable {k K : Type u} [Field k] [Field K]
    {G : GroupScheme (Spec (CommRingCat.of k))}

section Extension
variable [Algebra k K]
local notation "bc" => algebraBaseMap k K
local notation "Z" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

private theorem unit_extension (x : kˣ) :
    baseChangePointsEquiv bc (Gm (Spec (CommRingCat.of k))).toGrp Z
      ((Gm.pointsEquiv _ Z).symm (Units.map (secMap K).toMonoidHom
        (Units.map (algebraMap k K).toMonoidHom x)) ≫ (Gm.baseChangeIso bc).inv.hom.hom) =
    GroupScheme.constantPoint (Gm (Spec (CommRingCat.of k))).toGrp
      ((Gm.pointsEquiv _ (Over.mk (𝟙 _))).symm (Units.map (secMap k).toMonoidHom x))
        ((Over.map bc).obj Z) := by
  apply (Gm.pointsEquiv _ _).injective
  rw [← Gm.baseChangeUnitsEquiv_apply, ← Gm.pointsEquiv_baseChangeIso_hom,
    Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id,
    MulEquiv.apply_symm_apply]
  unfold GroupScheme.constantPoint
  rw [Gm.pointsEquiv_naturality, MulEquiv.apply_symm_apply]
  apply Units.ext
  change (Scheme.ΓSpecIso (CommRingCat.of K)).inv (algebraMap k K x.val) =
    (𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv x.val)
  rw [Category.id_comp, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem cocharacter_extension {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (x : kˣ) :
    fieldBaseChangePoint (F := K) (cocharacterPoint i ν x) =
      cocharacterPoint ((GroupScheme.baseChange bc).map i) (cocharacterLattice.baseChange bc T ν)
        (Units.map (algebraMap k K).toMonoidHom x) := by
  symm
  apply eq_baseChangeBasePoint_of
  simp only [cocharacterPoint, MonoidHom.coe_mk, OneHom.coe_mk,
    cocharacterLattice.groupHom_baseChange, Grp.comp_hom_hom]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, baseChangePointsEquiv_comp,
    baseChangePointsEquiv_comp, unit_extension]
  unfold GroupScheme.constantPoint
  simp only [Category.assoc]

end Extension

attribute [local instance] SplitPinning.towerAffine

variable [IsAffineHom G.X.hom] (p : SplitPinning G) (φ : k ≃+* K)

/-- Transport the supplied pinning and the rational points together. -/
def scalar : RootPointMap p (p.baseChangeAlong φ) φ := by
  letI : Algebra k K := φ.toRingHom.toAlgebra
  refine { f := fieldBaseChangePoint (F := K)
           e := Equiv.refl _
           simple := fun i => (p.baseChangeAlong_simple_iff φ i).symm
           pairing := fun i j => (p.baseChangeAlongRootDatumEquiv φ).toHom.pairing
           coroot := fun i x => cocharacter_extension p.inclusion (p.rootDatum.coroot i) x
           root := fun i y hy => ?_ }
  exact SplitPinning.baseChangeBasePoint_mem_subgroup (F := K) (p := p) _ hy

section Tower
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 40000
open TransferFactor
variable {F : Type u} [Field F] [Algebra F k] [Algebra F K]
  {S : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.X.hom]
  (P : GaloisPinningData F k S) (σ : k ≃ₐ[F] K)

private theorem square [Algebra k K] [IsScalarTower F k K] :
    (GroupScheme.baseChange (algebraBaseMap k K)).map
      ((GroupScheme.baseChange (algebraBaseMap F k)).map P.inclusion) ≫
        (groupTowerIso F k K S).inv =
      CommGroupScheme.groupHom (torusTowerIso F k K P.torus).inv ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map P.inclusion := by
  change _ ≫ (groupTowerIso F k K S).inv = (groupTowerIso F k K P.torus.toGrp).inv ≫ _
  rw [baseChange_map_eq_groupTowerIso F k K]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [IsAffineHom S.X.hom] in
private theorem base_map_left {H : GroupScheme (Spec (CommRingCat.of K))}
    (g : H ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj S) (z : rationalPoints H) :
    (basePoints F K S (rationalPoints.map g z)).left =
      z.left ≫ g.hom.hom.left ≫ pullback.fst S.X.hom (algebraBaseMap F K) := by
  rw [Splitting.basePoints_left, rationalPoints.map_apply, Over.comp_left, Category.assoc]

omit [IsAffineHom S.X.hom] in
private theorem tower_left [Algebra k K] [IsScalarTower F k K]
    (z : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj
        ((GroupScheme.baseChange (algebraBaseMap F k)).obj S))) :
    (basePoints F K S (rationalPoints.map (groupTowerIso F k K S).inv z)).left =
      z.left ≫ pullback.fst ((GroupScheme.baseChange (algebraBaseMap F k)).obj S).X.hom
        (algebraBaseMap k K) ≫ pullback.fst S.X.hom (algebraBaseMap F k) := by
  exact (base_map_left (groupTowerIso F k K S).inv z).trans
    (congrArg (z.left ≫ ·) (StarActionFiniteStage.groupTowerIsoOf_inv_projection _ _ _
      (algebraBaseMap_comp_algebraBaseMap F k K) S))

omit [IsAffineHom S.X.hom] in
private theorem coeff_left (f : k →ₐ[F] K)
    (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F k)).obj S)) :
    (Lie.affineMap S f (basePoints F k S y)).left =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ y.left ≫
        pullback.fst S.X.hom (algebraBaseMap F k) := by
  rw [Lie.affineMap_apply, Over.comp_left, Splitting.basePoints_left]
  rfl

omit [IsAffineHom S.X.hom] in
private theorem tower_point [Algebra k K] [IsScalarTower F k K]
    (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F k)).obj S)) :
    basePoints F K S (rationalPoints.map (groupTowerIso F k K S).inv
      (fieldBaseChangePoint (F := K) y)) = Lie.affineMap S (IsScalarTower.toAlgHom F k K)
        (basePoints F k S y) := by
  apply Over.OverMorphism.ext
  rw [tower_left, coeff_left, fieldBaseChangePoint_apply, ← Category.assoc,
    baseChangeBasePoint_fst, Category.assoc]
  rfl

private theorem transport_map {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    (B : SplitPinning H)
    (t : B.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj P.torus)
    (g : H ≅ (GroupScheme.baseChange (algebraBaseMap F K)).obj S)
    (hs : B.inclusion ≫ g.hom = CommGroupScheme.groupHom t.hom ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map P.inclusion) :
    ∃ (Q : GaloisPinningData F K S) (N : RootPointMap B Q.toSplitPinning (RingEquiv.refl K)),
      N.f = rationalPoints.map g.hom := by
  let Q := ScalarPinning.transport (K := F) (L := K) (G := S) (T := P.torus)
    B P.inclusion t g hs
  let e := torusTransportRootDatumEquiv t B.rootDatum
  have hb (i : B.rootIndex) : i ∈ B.base.support ↔ e.indexEquiv i ∈ Q.base.support := by
    change i ∈ B.base.support ↔ i ∈ (torusTransportBase t B.rootDatum B.base).support
    rw [torusTransportBase_support]
  exact ⟨Q, ofTorusIso (p := B) (q := Q.toSplitPinning) g.hom t e hs (fun _ => rfl) hb, rfl⟩

private theorem combine [Algebra k K] [IsScalarTower F k K]
    (B : SplitPinning ((GroupScheme.baseChange (algebraBaseMap k K)).obj
      ((GroupScheme.baseChange (algebraBaseMap F k)).obj S)))
    (M : RootPointMap P.toSplitPinning B σ.toRingEquiv)
    (hm : M.f = fieldBaseChangePoint (F := K))
    (hs : IsScalarTower.toAlgHom F k K = σ.toAlgHom)
    (ht : ∃ (Q : GaloisPinningData F K S) (N : RootPointMap B Q.toSplitPinning (RingEquiv.refl K)),
      N.f = rationalPoints.map (groupTowerIso F k K S).inv) :
    ∃ (Q : GaloisPinningData F K S) (L : RootPointMap P.toSplitPinning Q.toSplitPinning σ.toRingEquiv),
      ∀ y, basePoints F K S (L.f y) = Lie.affineMap S σ.toAlgHom (basePoints F k S y) := by
  obtain ⟨Q, N, hn⟩ := ht
  refine ⟨Q, M.trans N, fun y => ?_⟩
  change basePoints F K S (N.f (M.f y)) = _
  rw [hn, hm, ← hs]
  exact tower_point (K := K) y

/-- Along a coefficient field equivalence over the base, the rational point
map on pinnings realizes the usual change of coefficients on geometric points. -/
theorem exists_scalar :
    ∃ (Q : GaloisPinningData F K S) (M : RootPointMap P.toSplitPinning Q.toSplitPinning σ.toRingEquiv),
      ∀ y, basePoints F K S (M.f y) = Lie.affineMap S σ.toAlgHom (basePoints F k S y) := by
  let : Algebra k K := σ.toRingEquiv.toRingHom.toAlgebra
  let : IsScalarTower F k K := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
  apply combine P σ (P.toSplitPinning.baseChangeAlong σ.toRingEquiv)
    (scalar P.toSplitPinning σ.toRingEquiv) rfl rfl
  exact transport_map P (P.toSplitPinning.baseChangeAlong σ.toRingEquiv)
    (torusTowerIso F k K P.torus).symm (groupTowerIso F k K S).symm (square P)

end Tower
end Langlands.Endoscopy.Weighted.RootPointMap
