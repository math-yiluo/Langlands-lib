import Langlands.Endoscopy.Weighted.FacetTransporterRestrict
import Langlands.Endoscopy.Weighted.FacetSubsystemPlacement
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.RaoParabolicProof
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Reductive.PinningLattice
import Langlands.LocalField.ValuativeInfinite

/-! # Images of paired transporters under chart restrictions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace Chart.Restricts

section Split

variable {K : Type u} [Field K]
  {G H : GroupScheme (Spec (CommRingCat.of K))}
  {T U : CommGroupScheme (Spec (CommRingCat.of K))}
  {p : T.toGrp ⟶ G} {q : U.toGrp ⟶ H} {f : H ⟶ G}
  (e : T ≅ U) (hf : (CommGroupScheme.groupHom e.hom ≫ q) ≫ f = p)

include hf in
private theorem map_equivariance {α : characterLattice T} {x : Ga K ⟶ H}
    (hx : VectorGroup.IsTorusEquivariant q x (characterLattice.congr e α)) :
    VectorGroup.IsTorusEquivariant p (x ≫ f) α := by
  intro Z t c
  let u := t ≫ (CommGroupScheme.groupHom e.hom).hom.hom
  have hval : VectorGroup.charValue (characterLattice.congr e α) Z u =
      VectorGroup.charValue α Z t := by
    have he : u ≫ (CommGroupScheme.groupHom e.inv).hom.hom = t := by
      dsimp only [u]
      rw [Category.assoc, ← Grp.comp_hom_hom]
      change t ≫ (CommGroupScheme.groupHom (e.hom ≫ e.inv)).hom.hom = t
      rw [Iso.hom_inv_id, show CommGroupScheme.groupHom (𝟙 _) = 𝟙 _ from rfl,
        Grp.id_hom_hom, Category.comp_id]
    rw [characterLattice.congr_apply]
    unfold VectorGroup.charValue
    rw [comp_groupHom_comp, he]
  have ht : (u ≫ q.hom.hom) ≫ f.hom.hom = t ≫ p.hom.hom := by
    rw [← hf, Grp.comp_hom_hom, Grp.comp_hom_hom]
    simp only [u, Category.assoc]
  have hh := congrArg (fun v : Z ⟶ H.X => v ≫ f.hom.hom) (hx Z u c)
  dsimp only at hh
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, ht, hval] at hh
  simpa only [Grp.comp_hom_hom, Category.assoc] using hh

include hf in
private theorem map_relation {ν : cocharacterLattice T} {x y : Ga K ⟶ H}
    {Z : Over (Spec (CommRingCat.of K))}
    (h : RootCell.RelationOver q (cocharacterLattice.congr e ν) x y Z) :
    RootCell.RelationOver p ν (x ≫ f) (y ≫ f) Z := by
  intro a b a' b' z hz ha hb
  have hh := congrArg (fun v : Z ⟶ H.X => v ≫ f.hom.hom) (h a b a' b' z hz ha hb)
  dsimp only [RootCell.RelationAt] at hh ⊢
  rw [← hf]
  have he : (CommGroupScheme.groupHom (cocharacterLattice.congr e ν)).hom.hom =
      (CommGroupScheme.groupHom ν).hom.hom ≫ (CommGroupScheme.groupHom e.hom).hom.hom := rfl
  simp only [MonObj.mul_comp, Grp.comp_hom_hom, he, Category.assoc] at hh ⊢
  exact hh

end Split

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : Chart S P} {h : S ⊆ R} {j : M.G ⟶ C.G}
  (hj : C.Restricts M h j)

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
attribute [local instance] Facet.affineBaseChange

private def torusIso (C : Chart R P) (M : Chart S P) :
    C.p.toSplitPinning.torus ≅ M.p.toSplitPinning.torus :=
  C.p.toSplitPinning.isSplitTorus.isoOfCharacterEquiv M.p.toSplitPinning.isSplitTorus
    (C.L.weight.symm.trans M.L.weight).toAddEquiv

private theorem torusIso_weight (χ : D.X) :
    characterLattice.congr (torusIso C M) (C.L.weight χ) = M.L.weight χ := by
  rw [torusIso, IsSplitTorus.character_congr_isoOfCharacterEquiv]
  change M.L.weight (C.L.weight.symm (C.L.weight χ)) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem torusIso_root (a : S) :
    characterLattice.congr (torusIso C M)
        (C.p.toSplitPinning.rootDatum.root (C.L.index.symm (Set.inclusion h a))) =
      M.p.toSplitPinning.rootDatum.root (M.L.index.symm a) := by
  rw [← C.L.root, ← M.L.root, Equiv.apply_symm_apply, Equiv.apply_symm_apply, torusIso_weight]

private theorem torusIso_coroot (a : S) :
    cocharacterLattice.congr (torusIso C M)
        (C.p.toSplitPinning.rootDatum.coroot (C.L.index.symm (Set.inclusion h a))) =
      M.p.toSplitPinning.rootDatum.coroot (M.L.index.symm a) := by
  apply M.p.toSplitPinning.isSplitTorus.isPerfPair_latticePairing.bijective_right.injective
  apply LinearMap.ext
  intro ψ
  obtain ⟨χ, rfl⟩ := M.L.weight.surjective ψ
  have hC := C.L.pairing (C.L.index.symm (Set.inclusion h a)) χ
  have hM := M.L.pairing (M.L.index.symm a) χ
  rw [C.p.toSplitPinning.isRootDatum.1, Equiv.apply_symm_apply] at hC
  rw [M.p.toSplitPinning.isRootDatum.1, Equiv.apply_symm_apply] at hM
  have he := latticePairing_congr (torusIso C M) (C.L.weight χ)
    (C.p.toSplitPinning.rootDatum.coroot (C.L.index.symm (Set.inclusion h a)))
  rw [torusIso_weight, hC] at he
  exact he.trans hM.symm

include hj in
private theorem torusIso_square :
    CommGroupScheme.groupHom (torusIso C M).hom ≫ M.torusIncl ≫ (BC).map j = C.torusIncl := by
  let : Infinite F := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField F
  let : Infinite K := Infinite.of_injective _ (algebraMap F K).injective
  let : IsAffine ((BC).obj C.G).X.left := isAffine_of_isAffineHom ((BC).obj C.G).X.hom
  apply Grp.hom_ext
  apply C.p.toSplitPinning.isSplitTorus.hom_ext_kpoints
  intro z
  let t := AffineWeil.sectionsCoeffEquiv K C.p.toSplitPinning.torus.toGrp z
  obtain ⟨b, hb, hv⟩ := hj.torus t
  have he : t ≫ (CommGroupScheme.groupHom (torusIso C M).hom).hom.hom = b := by
    apply EquivariantCharacterValueDescent.eq_of_characterValue_eq M.p.isSplitTorus
    intro ψ
    obtain ⟨χ, rfl⟩ := M.L.weight.surjective ψ
    rw [hv χ, ← torusIso_weight (C := C), characterLattice.congr_apply,
      ← Lie.characterValue_comp, Iso.hom_inv_id_assoc]
  apply (AffineWeil.sectionsCoeffEquiv K ((BC).obj C.G)).injective
  apply (Lie.affineBaseChangeEquiv F K C.G K).injective
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
    ← Unramified.RaoParabolic.sectionsCoeffEquiv_comp, ← Unramified.RaoParabolic.sectionsCoeffEquiv_comp,
    ← Unramified.RaoParabolic.sectionsCoeffEquiv_comp, ← Unramified.RaoParabolic.sectionsCoeffEquiv_comp,
    Lie.affineBaseChangeEquiv_target]
  change Lie.affineBaseChangeEquiv F K M.G K
      ((t ≫ (CommGroupScheme.groupHom (torusIso C M).hom).hom.hom) ≫ M.torusIncl.hom.hom) ≫
      j.hom.hom = Lie.affineBaseChangeEquiv F K C.G K (t ≫ C.torusIncl.hom.hom)
  rw [he, ← M.point_eq, ← C.point_eq, hb]

private def placementOfRestriction (hj : C.Restricts M h j) : C.Placement j where
  p := M.p
  g := M.g
  e := torusIso C M
  square := by
    have he := hj.torusIso_square
    rw [torusIncl, Category.assoc] at he
    exact he

include hj in
private theorem pinnedMap_raw (a : S) :
    Lie.targetMapLinear hj.placementOfRestriction.pinnedMap K (M.raw a) =
      C.raw (Set.inclusion h a) := by
  apply (Placement.move C.g).injective
  rw [hj.placementOfRestriction.move_pinnedMap, Placement.move_apply, Placement.move_apply]
  exact hj.map_root a

private theorem inner_point (C : Chart R P)
    (z : Lie.AffinePoints ((BC).obj C.G) K) :
    Lie.affineBaseChangeEquiv F K C.G K
        (z ≫ (((BC).obj C.G).innerIso (sectionOver K C.g)).hom.hom.hom) =
      C.g * Lie.affineBaseChangeEquiv F K C.G K z * C.g⁻¹ := by
  rw [comp_innerIso_hom, _root_.map_mul, _root_.map_mul, map_inv,
    affineBaseChangeEquiv_constantPoint_sectionOver]

include hj in
private theorem pinnedMap_point (z : Lie.AffinePoints ((BC).obj M.G) K) :
    (M.g * Lie.affineBaseChangeEquiv F K M.G K z * M.g⁻¹) ≫ j.hom.hom =
      C.g * Lie.affineBaseChangeEquiv F K C.G K
        (z ≫ hj.placementOfRestriction.pinnedMap.hom.hom) * C.g⁻¹ := by
  rw [← inner_point, ← Lie.affineBaseChangeEquiv_target, ← inner_point]
  apply congrArg (Lie.affineBaseChangeEquiv F K C.G K)
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,
    Placement.pinnedMap, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

local instance : IsAffineHom (Ga K).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of K) 1

include hj in
/-- A rank-one lift maps to a lift of the included root with unchanged scalar. -/
theorem map_isRootLift {a : S} {c : Kˣ} {n : Points K M.G} (hn : M.IsRootLift a c n) :
    C.IsRootLift (Set.inclusion h a) c (n ≫ j.hom.hom) := by
  obtain ⟨x, y, hx, hy, hxy, hc, rfl⟩ := hn
  let f := hj.placementOfRestriction.pinnedMap
  have hf : (CommGroupScheme.groupHom (torusIso C M).hom ≫ M.p.toSplitPinning.inclusion) ≫ f =
      C.p.toSplitPinning.inclusion := hj.placementOfRestriction.pinnedMap_square
  refine ⟨x ≫ f, y ≫ f, ?_, ?_, ?_, ?_, ?_⟩
  · apply map_equivariance _ hf
    rwa [torusIso_root]
  · apply map_equivariance _ hf
    rwa [map_neg, torusIso_root]
  · intro Z
    apply map_relation _ hf
    rw [torusIso_coroot]
    exact hxy Z
  · rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, ← map_smul, hc]
    exact hj.pinnedMap_raw a
  · rw [hj.pinnedMap_point]
    simp only [MonObj.mul_comp, simpleRootPoint, Grp.comp_hom_hom, Category.assoc, f]

/-- Extend a family of images by the identity outside the subsystem. -/
private def imageLifts (_h : S ⊆ R) (j : M.G ⟶ C.G) (n : S → Points K M.G)
    (a : R) : Points K C.G :=
  if ha : a.val ∈ S then n ⟨a.val, ha⟩ ≫ j.hom.hom else 1

private theorem imageLifts_apply (n : S → Points K M.G) (a : S) :
    imageLifts h j n (Set.inclusion h a) = n a ≫ j.hom.hom := by
  simp only [imageLifts, dite_eq_left a.property]

private theorem imageLifts_prod (n : S → Points K M.G) (l : List S) :
    (l.map n).prod ≫ j.hom.hom =
      ((l.map (Set.inclusion h)).map (imageLifts h j n)).prod := by
  induction l with
  | nil => exact MonObj.one_comp _
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, MonObj.mul_comp, ih, imageLifts_apply]

private theorem image_coboundary (g : Points K M.G) (σ : Gal(K/F))
    {b : Lie.AffinePoints M.p.toSplitPinning.torus.toGrp K}
    {t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {n : S → Points K M.G} {l : List S}
    (ht : M.point b ≫ j.hom.hom = C.point t)
    (hg : g⁻¹ * (σ • g) = M.point b * (l.map n).prod) :
    (g ≫ j.hom.hom)⁻¹ * (σ • (g ≫ j.hom.hom)) =
      C.point t * ((l.map (Set.inclusion h)).map (imageLifts h j n)).prod := by
  have he := congrArg (fun v : Points K M.G => v ≫ j.hom.hom) hg
  dsimp only at he
  rw [MonObj.mul_comp, GrpObj.inv_comp, galois_comp, MonObj.mul_comp, ht,
    imageLifts_prod (h := h)] at he
  exact he

end Chart.Restricts

open Chart.Restricts

/-- A pair of chart inclusions transports the same word with the same graded
parameters and the same graded torus characters. -/
theorem pairedTransportersRestrict : PairedTransportersRestrictStatement.{i,x,y,r,u,u'} := by
  intro D R S k _ _ F _ _ _ _ L _ _ _ _ A B P A' B' Q C E M M' h j j' N _ _ hj hj' g g' hg
  obtain ⟨hfix, hfix', hword⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    rw [← galois_comp, hfix σ hσ]
  · intro σ hσ
    rw [← galois_comp, hfix' σ hσ]
  intro τ σ σ' hσ hσ'
  obtain ⟨b, b', l, n, n', he, he', hl, hv⟩ := hword τ σ σ' hσ hσ'
  obtain ⟨t, ht, hχ⟩ := hj.exists_lift b
  obtain ⟨t', ht', hχ'⟩ := hj'.exists_lift b'
  refine ⟨t, t', l.map (Set.inclusion h), imageLifts h j n, imageLifts h j' n',
    image_coboundary (h := h) (j := j) g σ ht he,
    image_coboundary (h := h) (j := j') g' σ' ht' he', ?_, ?_⟩
  · intro a ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    obtain ⟨c, c', x, y, hn, hn', hrest⟩ := hl d hd
    rw [imageLifts_apply, imageLifts_apply]
    exact ⟨c, c', x, y, hj.map_isRootLift hn, hj'.map_isRootLift hn', hrest⟩
  · intro χ
    rw [← hχ χ, ← hχ' χ]
    exact hv χ

end Langlands.Endoscopy.Weighted.Facet
