import Langlands.Endoscopy.Weighted.FacetRechart
import Langlands.Endoscopy.Weighted.FacetSubsystemChartProof
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.FacetHyperspecialIntegralLift
import Langlands.Endoscopy.Weighted.FacetSplitChartRelations
import Langlands.Endoscopy.Weighted.FacetPinnedWeightProof
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Endoscopy.Weighted.KostantLiftGalois
import Langlands.GroupScheme.Rational.FixedSubtorusReflections
import Langlands.GroupScheme.Torus.FiniteMatrixRowWeightCocharacter
import Langlands.GroupScheme.Reductive.AffineSplitWeylNormalization

/-! # Comparing an inherited reflection representative with a pinned lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Rechart

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite GroupScheme Ngo Nonstandard
open GroupScheme.LocalSplitCell GroupScheme.LinkedRootParametrization
open GroupScheme.RankOneRootCellRelation (charValue_eq_cu)
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

local instance (A : Type u) [CommRing A] : IsAffineHom (Ga A).X.hom :=
  VectorGroup.isAffineHom_groupScheme _ 1

section Split
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {p : SplitPinning G} {q : SplitPinning H}
  (m : KostantRootMaps p (fun _ => 1)) (a : p.base.support)

omit [IsAffineHom G.X.hom] in
private theorem scale_point (x : Ga K ⟶ G) (c t : K) :
    simpleRootPoint (scaleHom c ≫ x) t = simpleRootPoint x (c * t) := by
  simp only [simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint, map_mul]
  let Z := (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))
  have h : baseScalar Z c = (Scheme.ΓSpecIso (CommRingCat.of K)).inv c := by
    change (Spec.map (CommRingCat.ofHom (algebraMap K K))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c) = _
    rw [LocalWeylNormalization.specMap_appTop_inv]
    rfl
  have e := rootPoint_scaleHom c x Z (secMap K t)
  rw [h] at e
  exact e

private theorem scaled (v : Kˣ) :
    simpleRootPoint (m.pos a) v * simpleRootPoint (m.neg a) (-(v⁻¹).val) *
      simpleRootPoint (m.pos a) v =
      (cartanCoroot p a v ≫ p.inclusion.hom.hom) * m.simpleLift a := by
  let Z := (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))
  let u := Units.map (secMap K).toMonoidHom v
  have h : cartanCoroot p a v ≫ p.inclusion.hom.hom =
      cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a) u := by
    rw [cartanCoroot, Category.assoc]
    rfl
  have hi : secMap K (v⁻¹).val = (u⁻¹).val := by
    unfold u
    rw [← map_inv]
    rfl
  rw [h]
  simp only [KostantRootMaps.simpleLift, simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint,
    map_neg, map_one]
  change rootPoint (m.pos a) Z u.val * rootPoint (m.neg a) Z (-(secMap K (v⁻¹).val)) * _ = _
  rw [hi]
  refine rankOne_scaled_word (rootPoint (m.pos a) Z) (rootPoint (m.neg a) Z)
    (cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a)) (rootPoint_add _ _)
    (rootPoint_add _ _) (rootPoint_gauss m a Z) u ?_
  have e := m.pos_weight a Z ((Gm.pointsEquiv _ Z).symm u ≫
    (CommGroupScheme.groupHom (p.rootDatum.coroot a)).hom.hom) (u⁻¹).val
  rw [charValue_eq_cu, cu_cocharacterAt, KostantTransition.pairing_two, zpow_two,
    ← Units.val_mul, mul_inv_cancel_right] at e
  simp only [Category.assoc] at e
  rw [cocharacterPointAt_apply]
  exact e

private theorem mapped_weight (j : H ⟶ G) (f : p.torus ⟶ q.torus)
    (hsq : CommGroupScheme.groupHom f ≫ q.inclusion ≫ j = p.inclusion)
    {x : Ga K ⟶ H} {χ : characterLattice q.torus} {ψ : characterLattice p.torus}
    (hx : VectorGroup.IsTorusEquivariant q.inclusion x χ) (he : f ≫ χ = ψ) :
    VectorGroup.IsTorusEquivariant p.inclusion (x ≫ j) ψ := by
  intro Z t c
  have e := congrArg (fun z => z ≫ j.hom.hom) (hx Z (t ≫ (CommGroupScheme.groupHom f).hom.hom) c)
  rw [← hsq, ← he]
  simp only [MonObj.mul_comp, GrpObj.inv_comp, VectorGroup.charValue,
    Grp.comp_hom_hom, ← Category.assoc, comp_groupHom_comp] at e ⊢
  exact e

private theorem mapped_relation (j : H ⟶ G) (f : p.torus ⟶ q.torus)
    (hsq : CommGroupScheme.groupHom f ≫ q.inclusion ≫ j = p.inclusion)
    {x y : Ga K ⟶ H} {ν : cocharacterLattice q.torus} {ν' : cocharacterLattice p.torus}
    (hr : ∀ Z, RootCell.RelationOver q.inclusion ν x y Z) (he : ν' ≫ f = ν) :
    ∀ Z, RootCell.RelationOver p.inclusion ν' (x ≫ j) (y ≫ j) Z := by
  intro Z s t s' t' u hu hs ht
  have e₀ := hr Z s t s' t' u hu hs ht
  rw [← hsq]
  unfold RootCell.RelationAt at e₀ ⊢
  rw [← he] at e₀
  have e := congrArg (fun z => z ≫ j.hom.hom) e₀
  simp only [MonObj.mul_comp, Grp.comp_hom_hom, ← Category.assoc, comp_groupHom_comp] at e ⊢
  exact e

/-- In a simple-root frame, the positive tangent determines both root maps and
hence the entire normalizer representative. -/
theorem mapped_lift [LocallyOfFiniteType G.X.hom] (h2 : (2 : K) ≠ 0)
    (j : H ⟶ G) (f : p.torus ⟶ q.torus)
    (hsq : CommGroupScheme.groupHom f ≫ q.inclusion ≫ j = p.inclusion)
    (b : q.rootIndex) (hχ : f ≫ q.rootDatum.root b = p.rootDatum.root a)
    (hν : p.rootDatum.coroot a ≫ f = q.rootDatum.coroot b)
    (x y : Ga K ⟶ H) (hx : VectorGroup.IsTorusEquivariant q.inclusion x (q.rootDatum.root b))
    (hy : VectorGroup.IsTorusEquivariant q.inclusion y (-q.rootDatum.root b))
    (hr : ∀ Z, RootCell.RelationOver q.inclusion (q.rootDatum.coroot b) x y Z)
    (c : Kˣ) (hc : c.val • Lie.targetMapLinear (x ≫ j) K (gaEpsilon K) = p.pinning.rootVector a) :
    (simpleRootPoint x 1 * simpleRootPoint y (-1) * simpleRootPoint x 1) ≫ j.hom.hom =
      (cartanCoroot p a c⁻¹ ≫ p.inclusion.hom.hom) * m.simpleLift a := by
  have hx' := mapped_weight j f hsq hx hχ
  have hneg : f ≫ (-q.rootDatum.root b) = -p.rootDatum.root a := by
    rw [Preadditive.comp_neg, hχ]
  have hy' := mapped_weight j f hsq hy hneg
  obtain ⟨s, hs, ht⟩ := PinnedOrbit.linked_scale h2 m a hx' hy' (mapped_relation j f hsq hr hν)
  have hcs : s = (c⁻¹).val := by
    rw [hs, smul_smul] at hc
    have hsc := smul_left_injective K (p.pinning.rootVector_ne_zero a)
      (hc.trans (one_smul K _).symm)
    exact mul_left_cancel₀ c.ne_zero (hsc.trans (Units.mul_inv c).symm)
  rw [hcs] at hs ht
  let w := p.linkedRootParametrization a.val
  have hp : x ≫ j = scaleHom (c⁻¹).val ≫ m.pos a := by
    refine KostantGalois.eq_of_isTorusEquivariant' (KostantTransition.pairing_two a)
      w.positive_represents w.positive_equivariant hx' (isTorusEquivariant_scaleHom (m.pos_weight a) _) ?_
    have htangent := m.tangent a
    rw [Int.cast_one, one_smul] at htangent
    rw [targetMap_scaleHom_comp_gaEpsilon, htangent, hs]
  have hn : y ≫ j = scaleHom c.val ≫ m.neg a := by
    have hp' : latticePairing p.torus (-p.rootDatum.root a) (-p.rootDatum.coroot a) = 2 := by
      rw [LinearMap.map_neg₂, map_neg, neg_neg, KostantTransition.pairing_two]
    refine KostantGalois.eq_of_isTorusEquivariant' hp' w.negative_represents w.negative_equivariant
      hy' (isTorusEquivariant_scaleHom (m.neg_weight a) _) ?_
    rw [targetMap_scaleHom_comp_gaEpsilon, ht, smul_smul, Units.mul_inv, one_smul]
  rw [MonObj.mul_comp, MonObj.mul_comp]
  have map_point (z : Ga K ⟶ H) (t : K) :
      simpleRootPoint z t ≫ j.hom.hom = simpleRootPoint (z ≫ j) t := by
    simp only [simpleRootPoint, Grp.comp_hom_hom, Category.assoc]
  rw [map_point, map_point]
  rw [hp, hn, scale_point, scale_point, mul_one, mul_neg_one, ← scaled, inv_inv]

end Split
section Geometric
open GeometricLie
attribute [local instance] Facet.affineBaseChange

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : Chart S P} {h : S ⊆ R} {j : M.G ⟶ C.G}

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)

/-- The pinned group in chart coordinates. -/
def embed (C : Chart R P) : Lie.AffinePoints ((BC).obj C.G) K →* Points K C.G :=
  (MulAut.conj C.g).toMonoidHom.comp (Lie.affineBaseChangeEquiv F K C.G K).toMonoidHom

theorem embed_apply (C : Chart R P) (z : Lie.AffinePoints ((BC).obj C.G) K) :
    embed C z = C.g * Lie.affineBaseChangeEquiv F K C.G K z * C.g⁻¹ := rfl

theorem embed_point (C : Chart R P) (t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    embed C (t ≫ C.p.toSplitPinning.inclusion.hom.hom) = C.point t := rfl

theorem embed_adjoint (C : Chart R P) (z : Lie.AffinePoints ((BC).obj C.G) K)
    (X : Additive (lieKernel ((BC).obj C.G) K)) :
    adjoint C.G K (embed C z) (Chart.Placement.move C.g X) =
      Chart.Placement.move C.g (adjoint ((BC).obj C.G) K z X) := by
  rw [Chart.Placement.move_apply, Chart.Placement.move_apply, ← Module.End.mul_apply,
    ← map_mul, embed_apply, inv_mul_cancel_right, map_mul, Module.End.mul_apply,
    Lie.kernelBaseChangeLinearEquiv_adjoint]

private abbrev frame (C : Chart R P) := ((BC).obj C.G).innerIso (sectionOver K C.g)

private theorem frame_point (C : Chart R P) (z : Lie.AffinePoints ((BC).obj C.G) K) :
    Lie.affineBaseChangeEquiv F K C.G K (z ≫ (frame C).hom.hom.hom) = embed C z := by
  rw [frame, comp_innerIso_hom, map_mul, map_mul, map_inv,
    affineBaseChangeEquiv_constantPoint_sectionOver, embed_apply]

private def inclusion (C : Chart R P) (M : Chart S P) (j : M.G ⟶ C.G) :
    (BC).obj M.G ⟶ (BC).obj C.G := (frame M).hom ≫ (BC).map j ≫ (frame C).inv

private theorem inclusion_point (C : Chart R P) (M : Chart S P) (j : M.G ⟶ C.G)
    (x : Lie.AffinePoints ((BC).obj M.G) K) :
    embed C (x ≫ (inclusion C M j).hom.hom) = embed M x ≫ j.hom.hom := by
  rw [← frame_point, ← frame_point, Category.assoc, ← Grp.comp_hom_hom, inclusion,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Grp.comp_hom_hom,
    ← Category.assoc, Lie.affineBaseChangeEquiv_target]

private theorem inclusion_lie (C : Chart R P) (M : Chart S P) (j : M.G ⟶ C.G)
    (x : Additive (lieKernel ((BC).obj M.G) K)) :
    Chart.Placement.move C.g (Lie.targetMapLinear (inclusion C M j) K x) =
      Lie.targetMapLinear j K (Chart.Placement.move M.g x) := by
  rw [Chart.Placement.move, Chart.Placement.move, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Lie.targetEquiv_apply, Lie.targetEquiv_apply, ← LinearMap.comp_apply,
    ← Lie.targetMapLinear_comp, inclusion, frame, frame, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Lie.targetMapLinear_comp, LinearMap.comp_apply,
    Lie.kernelBaseChangeLinearEquiv_target]

private theorem inclusion_torus (C : Chart R P) (M : Chart S P) (j : M.G ⟶ C.G)
    (hj : IsClosedSubgroup j)
    (ht : ∀ a, ∃ b, M.point b ≫ j.hom.hom = C.point a) :
    ∃ f : C.p.toSplitPinning.torus ⟶ M.p.toSplitPinning.torus,
      CommGroupScheme.groupHom f ≫ M.p.toSplitPinning.inclusion ≫ inclusion C M j =
        C.p.toSplitPinning.inclusion ∧
      ∀ a, M.point (a ≫ (CommGroupScheme.groupHom f).hom.hom) ≫ j.hom.hom = C.point a := by
  have : Smooth C.p.toSplitPinning.torus.toGrp.X.hom := C.p.toSplitPinning.isSplitTorus.smooth
  have hcl := M.isMaximalSplitTorus_torusIncl.1.2.comp (hj.baseChange (algebraBaseMap F K))
  have ht' : ∀ a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      ∃ b : Lie.AffinePoints M.p.toSplitPinning.torus.toGrp K, b ≫ (M.torusIncl ≫ (BC).map j).hom.hom =
      a ≫ C.torusIncl.hom.hom := by
    intro a
    obtain ⟨b, hb⟩ := ht a
    refine ⟨b, (Lie.affineBaseChangeEquiv F K C.G K).injective ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, Lie.affineBaseChangeEquiv_target,
      ← M.point_eq, ← C.point_eq, hb]
  obtain ⟨g, hg⟩ := exists_factor_of_rationalPoints_of_isSepClosed C.torusIncl hcl (by
    intro a
    obtain ⟨b, hb⟩ := ht' (AffineWeil.sectionsCoeffEquiv K _ a)
    refine ⟨(AffineWeil.sectionsCoeffEquiv K _).symm b, ?_⟩
    apply (AffineWeil.sectionsCoeffEquiv K ((BC).obj C.G)).injective
    change AffineWeil.sectionsCoeffEquiv K _
        (rationalPoints.map (M.torusIncl ≫ (BC).map j) ((AffineWeil.sectionsCoeffEquiv K _).symm b)) =
      AffineWeil.sectionsCoeffEquiv K _ (rationalPoints.map C.torusIncl a)
    rw [AffineWeil.sectionsCoeffEquiv_target, AffineWeil.sectionsCoeffEquiv_target,
      MulEquiv.apply_symm_apply, hb])
  let f : C.p.toSplitPinning.torus ⟶ M.p.toSplitPinning.torus := Additive.ofMul g
  have hsq : CommGroupScheme.groupHom f ≫ M.p.toSplitPinning.inclusion ≫ inclusion C M j =
      C.p.toSplitPinning.inclusion := by
    change g ≫ M.p.toSplitPinning.inclusion ≫ (frame M).hom ≫ (BC).map j ≫ (frame C).inv = _
    apply (cancel_mono (frame C).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [Chart.torusIncl, Category.assoc] at hg
    exact hg
  refine ⟨f, hsq, fun a => ?_⟩
  rw [← embed_point M, ← inclusion_point C M j, ← embed_point C, ← hsq]
  simp only [Grp.comp_hom_hom, Category.assoc]

variable (m : KostantRootMaps C.p.toSplitPinning (fun _ => 1))
  (l : List C.p.base.support) (d : C.p.base.support)

/-- The character action of a pinned word in the common lattice. -/
def wordAction (C : Chart R P) (l : List C.p.base.support) : D.X ≃ₗ[ℤ] D.X :=
  C.L.weight.trans ((simpleWord C.p.toSplitPinning l).val.weightEquiv.trans C.L.weight.symm)

theorem wordAction_apply (C : Chart R P) (l : List C.p.base.support) (χ : D.X) :
    C.L.weight (wordAction C l χ) = simpleWord C.p.toSplitPinning l • C.L.weight χ := by
  exact C.L.weight.apply_symm_apply (simpleWord C.p.toSplitPinning l • C.L.weight χ)

variable (a : R) (ha : simpleWord C.p.toSplitPinning l • C.p.toSplitPinning.rootDatum.root d.val =
    C.L.weight (D.datum.root a))

include ha in
theorem word_pairing (χ : D.X) :
    C.p.toSplitPinning.rootDatum.toLinearMap (C.L.weight χ)
        (C.p.toSplitPinning.rootDatum.coroot d.val) =
      D.datum.toLinearMap (wordAction C l χ) (D.datum.coroot a) := by
  let w := simpleWord C.p.toSplitPinning l
  have he : C.L.index (w.val.indexEquiv d.val) = a := by
    apply Subtype.ext
    apply D.datum.root.injective
    apply C.L.weight.injective
    rw [C.L.root, RootPairing.Equiv.root_indexEquiv_eq_smul]
    exact ha
  have hw : w.val • C.L.weight χ = C.L.weight (wordAction C l χ) :=
    (wordAction_apply C l χ).symm
  rw [← toLinearMap_smul_coroot _ w.val (C.L.weight χ) d.val, hw, C.L.pairing, he]

include ha in
theorem word_reflection :
    wordAction C l * D.datum.reflection (C.L.index d.val) = D.datum.reflection a * wordAction C l := by
  have he : wordAction C l (D.datum.root (C.L.index d.val)) = D.datum.root a := by
    apply C.L.weight.injective
    rw [wordAction_apply, C.L.root, ha]
  ext χ
  have e : D.datum.coroot' (C.L.index d.val) χ = D.datum.coroot' a (wordAction C l χ) :=
    (C.L.pairing d.val χ).symm.trans (word_pairing l d a ha χ)
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, RootPairing.reflection_apply,
    RootPairing.reflection_apply, map_sub, map_smul, he, e]

private theorem character_formula (hr : C.Restricts M h j)
    (f : C.p.toSplitPinning.torus ⟶ M.p.toSplitPinning.torus)
    (hf : ∀ t, M.point (t ≫ (CommGroupScheme.groupHom f).hom.hom) ≫ j.hom.hom =
      (C.rechart (embed C (l.map m.simpleLift).prod)).point t) (χ : D.X) :
    f ≫ M.L.weight χ = (simpleWord C.p.toSplitPinning l)⁻¹ • C.L.weight χ := by
  let : Infinite K := Langlands.AlgebraicGeometry.PointTopology.infinite_of_isSepClosed K
  apply Chart.character_ext C.p.isSplitTorus
  intro t
  obtain ⟨t', he, hχ⟩ := simpleWord_conjugates m l t
  obtain ⟨z, hz, hz'⟩ := hr.torus t'
  have he' := congrArg (embed C) he
  rw [map_mul, map_mul, map_inv, embed_point, embed_point] at he'
  have e := hf t
  rw [Chart.rechart_point, he', ← hz] at e
  refine (Lie.characterValue_comp f (M.L.weight χ) t).trans ?_
  rw [WeightImage.point_injective M (hr.comp_injective e), hz', hχ]

include ha in
private theorem coroot_formula (b : S) (hab : Set.inclusion h b = a)
    (f : C.p.toSplitPinning.torus ⟶ M.p.toSplitPinning.torus)
    (hf : ∀ χ, f ≫ M.L.weight χ = (simpleWord C.p.toSplitPinning l)⁻¹ • C.L.weight χ) :
    C.p.toSplitPinning.rootDatum.coroot d.val ≫ f =
      M.p.toSplitPinning.rootDatum.coroot (M.L.index.symm b) := by
  apply FixedSubtorusReflection.cocharacter_ext M.p.toSplitPinning.isSplitTorus
  intro χ
  obtain ⟨ψ, rfl⟩ := M.L.weight.surjective χ
  obtain ⟨φ, rfl⟩ := (wordAction C l).surjective ψ
  rw [← FixedSubtorusReflection.latticePairing_comp, hf, wordAction_apply, inv_smul_smul,
    ← C.p.toSplitPinning.isRootDatum.1, ← M.p.toSplitPinning.isRootDatum.1,
    M.L.pairing, Equiv.apply_symm_apply, word_pairing l d a ha, ← hab]

local instance {G : GroupScheme (Spec (CommRingCat.of F))} [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((BC).obj G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- Write the image of a reflection lift in the word frame of its root. -/
theorem lift_eq (hr : C.Restricts M h j) (b : S)
    (hw : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : K))
    (he : C.raw (Set.inclusion h b) = adjoint ((BC).obj C.G) K (l.map m.simpleLift).prod
      (C.p.pinning.rootVector d))
    {c : Kˣ} {n : Points K M.G} (hn : M.IsRootLift b c n) :
    n ≫ j.hom.hom = embed C (l.map m.simpleLift).prod *
      (C.point (cartanCoroot C.p.toSplitPinning d.val c⁻¹) * embed C (m.simpleLift d)) *
      (embed C (l.map m.simpleLift).prod)⁻¹ := by
  let w := (l.map m.simpleLift).prod
  let C' := C.rechart (embed C w)
  have hroot := word_weight m hw l d (χ := C.L.weight (D.datum.root (Set.inclusion h b)))
    (he ▸ C.nonzero (Set.inclusion h b)) (he ▸ C.mem (Set.inclusion h b))
  have ht : ∀ t, ∃ z, M.point z ≫ j.hom.hom = C'.point t := by
    intro t
    obtain ⟨t', e, -⟩ := simpleWord_conjugates m l t
    obtain ⟨z, hz, -⟩ := hr.torus t'
    have e' := congrArg (embed C) e
    rw [map_mul, map_mul, map_inv, embed_point, embed_point] at e'
    exact ⟨z, hz.trans (e'.symm.trans (C.rechart_point _ t).symm)⟩
  obtain ⟨f, hf, hf'⟩ := inclusion_torus C' M j hr.closed ht
  have hχ := character_formula m l hr f hf'
  have hα : f ≫ M.p.toSplitPinning.rootDatum.root (M.L.index.symm b) =
      C.p.toSplitPinning.rootDatum.root d.val := by
    rw [← M.L.root, Equiv.apply_symm_apply, hχ]
    change (simpleWord C.p.toSplitPinning l)⁻¹ •
      C.L.weight (D.datum.root (Set.inclusion h b)) = _
    rw [← hroot, inv_smul_smul]
  have hν := coroot_formula l d _ hroot b (h := h) rfl f hχ
  obtain ⟨x, y, hx, hy, hxy, hc, rfl⟩ := hn
  have htangent : c.val • Lie.targetMapLinear (x ≫ inclusion C' M j) K (gaEpsilon K) =
      C.p.pinning.rootVector d := by
    rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, ← map_smul, hc]
    apply (Chart.Placement.move C'.g).injective
    have hm : Chart.Placement.move M.g (M.raw b) = M.root b :=
      Chart.Placement.move_apply M.g _
    rw [inclusion_lie, hm]
    refine (hr.map_root b).trans ?_
    rw [Chart.root, he, ← Chart.Placement.move_apply C.g, ← embed_adjoint,
      Chart.Placement.move_apply C.g, Chart.Placement.move_apply C'.g]
    change _ = adjoint C.G K (embed C w * C.g)
      (Lie.kernelBaseChangeLinearEquiv F K C.G K (C.p.pinning.rootVector d))
    rw [map_mul, Module.End.mul_apply]
  have h2 := PinnedOrbit.two_ne_zero (p := C.p.toSplitPinning) hw d.val
  have e := congrArg (embed C') (mapped_lift m d h2 (inclusion C' M j) f hf
    (M.L.index.symm b) hα hν x y hx hy hxy c htangent)
  rw [inclusion_point] at e
  refine e.trans ?_
  have er (z : Lie.AffinePoints ((BC).obj C.G) K) :
      embed C' z = embed C w * embed C z * (embed C w)⁻¹ := by
    change embed (C.rechart (embed C w)) z = _
    simp only [embed_apply, Chart.rechart, mul_inv_rev, mul_assoc]
  rw [er, map_mul, embed_point]

end Geometric
end Langlands.Endoscopy.Weighted.Facet.Rechart
