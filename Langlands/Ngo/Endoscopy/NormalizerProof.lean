import Langlands.Ngo.Endoscopy.Normalizer
import Langlands.Endoscopy.DualWeylProof
import Langlands.GroupScheme.Torus.WeylGroupSchemeFibreCardinality
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof

/-! # The quotient of the extended dual normalizer -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard SemidirectProduct
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence.ChevalleyData

variable (D : BasedDatum.{0,0,0})

namespace DualNormalizer

/-- Evaluation on the integral pairing, for all complex units, detects the full
contravariant map on cocharacters. -/
theorem action_faithful {a b : D.datum.Aut}
    (h : ∀ t, dualAction D a t = dualAction D b t) : a = b := by
  apply RootPairing.Equiv.coweightHom_injective D.datum
  apply MulOpposite.unop_injective
  ext y
  change a.coweightEquiv y = b.coweightEquiv y
  apply D.datum.flip.toPerfPair.injective
  ext x
  change D.datum.toLinearMap x (a.coweightEquiv y) = D.datum.toLinearMap x (b.coweightEquiv y)
  apply sub_eq_zero.mp
  apply splitTorus.eq_zero_of_forall_units_zpow_eq_one (k := ℂ)
  intro z
  let t : DualTorus D :=
    { toFun := fun u => z ^ (D.datum.toLinearMap x u.toAdd)
      map_one' := by simp
      map_mul' := by intro u v; simp [zpow_add] }
  rw [zpow_sub, mul_inv_eq_one]
  exact DFunLike.congr_fun (h t) (Multiplicative.ofAdd y)

private theorem section_range : (dualSection D).range =
    (SubgroupFunctor.range (dualTorusInclusion D)).carrier (𝟙_ _) := by
  ext g
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨dualTorusSections D t, rfl⟩
  · intro h
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp h
    obtain ⟨t, rfl⟩ := (dualTorusSections D).surjective y
    exact ⟨t, rfl⟩

private theorem compare_points :
    Subgroup.normalizer ((dualSection D).range : Set (DualPoints D)) =
      normalizerPoints (dualTorusInclusion D) ∧
    Subgroup.centralizer (dualSection D).range = (dualSection D).range := by
  let p := splitPinning (dualDatum D) ℂ
  have h := normalizerPointsInfiniteField ℂ _ p.isConnectedReductive p.torus p.inclusion
    ⟨p.isSplitTorus, p.isMaximalTorus.2.1⟩
  rw [section_range]
  refine ⟨h.1.symm, h.2.symm.trans ?_⟩
  rw [← torusCentralizer_carrier_base,
    maximalTorusCentralizer ℂ _ p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus]
  rfl

/-- Transport a Weyl element to the datum on the actual pinned torus. -/
private def transport : D.datum.weylGroup ≃* (splitPinning (dualDatum D) ℂ).rootDatum.weylGroup :=
  (flipWeyl D.datum).trans (rootDatumWeylGroupEquiv (splitDatumEquiv (dualDatum D) ℂ)).symm

private theorem transport_char (w : D.datum.weylGroup) (y : D.Y) :
    (transport D w).val.weightEquiv (charOf ℂ y) = charOf ℂ (w.val.coweightEquiv.symm y) := by
  let e := splitDatumEquiv (dualDatum D) ℂ
  have hy (z : D.Y) : e.weightEquiv (charOf ℂ z) = z :=
    (basedChevGroup ℂ (dualDatum D).datum (dualDatum D).base).splitPinningEquiv_weightMap_charOf z
  change e.symm.weightEquiv ((flipWeyl D.datum w).val.weightEquiv
      (e.symm.weightEquiv.symm (charOf ℂ y))) = _
  rw [show e.symm.weightEquiv = e.weightEquiv.symm by ext; rfl,
    LinearEquiv.symm_symm, hy, flipWeyl_weight]
  exact (LinearEquiv.symm_apply_eq _).mpr (hy _).symm

private theorem normalizing_action [Mono (dualTorusInclusion D).hom.hom.left]
    (n : normalizerPoints (dualTorusInclusion D)) (w : D.datum.weylGroup)
    (h : weylAction (dualTorusInclusion D) n = (transport D w).val.weightEquiv)
    (t : DualTorus D) :
    (show DualPoints D from n.val) * dualSection D t * (show DualPoints D from n.val)⁻¹ =
      dualSection D (dualAction D w.val t) := by
  let i := dualTorusInclusion D
  have he : normalizingAut i n = torusAut ℂ w.val.coweightEquiv.toAddEquiv := by
    apply Iso.symm_bijective.injective
    apply Iso.ext
    have hT : IsSplitTorus (Tk (X := D.Y) ℂ).toGrp := (splitPinning (dualDatum D) ℂ).isSplitTorus
    apply IsSplitTorus.hom_ext_of_characters hT
    intro χ
    obtain ⟨y, rfl⟩ := (charEquiv (X := D.Y) ℂ).surjective χ
    rw [charEquiv_apply, Iso.symm_hom, Iso.symm_hom, torusAut_inv_comp_charOf,
      ← weylAction_apply, h]
    exact transport_char D w y
  have hn := isNormalizingPoint_normalizingAut i n
  rw [IsNormalizingPoint, he, groupHom_torusAut_hom] at hn
  have h' := congrArg (fun f => dualTorusSections D t ≫ f.hom.hom) hn
  have hc : (complexDual D).constantPoint n.val (𝟙_ _) = n.val := constantPoint_self _ _
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
    hc, ← Category.assoc, dualTorusSections_precomp] at h'
  exact h'

/-- The inner conjugations on the torus induced by the connected group are
precisely the original Weyl actions. -/
private theorem connected_actions :
    (∀ g ∈ Subgroup.normalizer (dualSection D).range, ∃ w : D.datum.weylGroup,
      ∀ t, g * dualSection D t * g⁻¹ = dualSection D (dualAction D w.val t)) ∧
    (∀ w : D.datum.weylGroup, ∃ g : DualPoints D,
      ∀ t, g * dualSection D t * g⁻¹ = dualSection D (dualAction D w.val t)) := by
  let p := splitPinning (dualDatum D) ℂ
  let i := dualTorusInclusion D
  let : IsClosedImmersion i.hom.hom.left := p.isMaximalTorus.2.1
  have himage : weylImage i = p.rootDatum.weylGroup.map (RootPairing.Equiv.weightHom p.rootDatum) :=
    (weylGroup ℂ _ p.isConnectedReductive p.torus p.isSplitTorus p.inclusion p.isMaximalTorus
      p.rootIndex p.rootDatum p.isRootDatum).1
  constructor
  · intro g hg
    rw [(compare_points D).1] at hg
    let n : normalizerPoints i := ⟨g, hg⟩
    have hmem : weylAction i n ∈ weylImage i := ⟨n, rfl⟩
    rw [himage] at hmem
    obtain ⟨a, ha, he⟩ := hmem
    obtain ⟨w, hw⟩ := (transport D).surjective ⟨a, ha⟩
    refine ⟨w, normalizing_action D n w ?_⟩
    rw [hw]
    exact he.symm
  · intro w
    have hmem : (transport D w).val.weightEquiv ∈ weylImage i := by
      rw [himage]
      exact ⟨_, (transport D w).property, rfl⟩
    obtain ⟨n, hn⟩ := hmem
    exact ⟨n.val, normalizing_action D n w hn⟩

private theorem conjugate (n : ExtendedDual D) (t : DualTorus D) :
    n * extendedSection D t * n⁻¹ = inl (n.left *
      dualSection D (dualAction D n.right.val t) * n.left⁻¹) := by
  change n * inl (dualSection D t) * n⁻¹ = _
  rw [← dualPointAction_section, map_mul, map_mul, inl_aut, map_inv, map_inv]
  conv_lhs => rw [← inl_left_mul_inr_right n]
  group

private theorem normalizes (n : ExtendedDual D) (f : MulAut (DualTorus D))
    (h : ∀ t, n * extendedSection D t * n⁻¹ = extendedSection D (f t)) :
    n ∈ extendedNormalizer D := by
  rw [extendedNormalizer, Subgroup.mem_normalizer_iff_conj_image_eq]
  ext g
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨f t, (h t).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := f.surjective t
    exact ⟨_, ⟨s, rfl⟩, h s⟩

private theorem left_normalizes (n : extendedNormalizer D) :
    n.val.left ∈ Subgroup.normalizer (dualSection D).range := by
  have hr : inr n.val.right ∈ extendedNormalizer D := by
    apply normalizes D _ (dualAction D n.val.right.val)
    intro t
    rw [conjugate, left_inr, right_inr, one_mul, inv_one, mul_one]
    rfl
  have hl : inl n.val.left ∈ extendedNormalizer D := by
    have h := (extendedNormalizer D).mul_mem n.property ((extendedNormalizer D).inv_mem hr)
    rwa [show n.val * (inr n.val.right)⁻¹ = inl n.val.left from
      mul_inv_eq_iff_eq_mul.mpr (inl_left_mul_inr_right n.val).symm] at h
  have hmem (x : DualPoints D) : (inl x : ExtendedDual D) ∈ (extendedSection D).range ↔
      x ∈ (dualSection D).range := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, inl_injective ht⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro x
  rw [← hmem, ← hmem, map_mul, map_mul, map_inv]
  exact Subgroup.mem_normalizer_iff.mp hl _

/-- The two coordinates visible from the outer projection and the action on the torus. -/
private def Represents (n : ExtendedDual D) (v : ExtendedWeyl D) : Prop :=
  v.right = n.right ∧ ∀ t, n * extendedSection D t * n⁻¹ =
    extendedSection D (dualAction D (extendedAut D v) t)

private theorem represents_of_left (n : ExtendedDual D) (v : ExtendedWeyl D)
    (hr : v.right = n.right)
    (hl : ∀ t, n.left * dualSection D t * n.left⁻¹ = dualSection D (dualAction D v.left.val t)) :
    Represents D n v := by
  refine ⟨hr, fun t => ?_⟩
  rw [conjugate, hl, extendedAut_apply, map_mul, MulAut.mul_apply, hr]
  rfl

private theorem exists_image (n : extendedNormalizer D) :
    ∃ v, Represents D n.val v := by
  obtain ⟨w, hw⟩ := (connected_actions D).1 n.val.left (left_normalizes D n)
  exact ⟨⟨w, n.val.right⟩, represents_of_left D _ _ rfl hw⟩

private theorem exists_lift (v : ExtendedWeyl D) :
    ∃ n : extendedNormalizer D, Represents D n.val v := by
  obtain ⟨g, hg⟩ := (connected_actions D).2 v.left
  let n : ExtendedDual D := ⟨g, v.right⟩
  have h := represents_of_left D n v rfl hg
  exact ⟨⟨n, normalizes D n _ h.2⟩, h⟩

private theorem unique {n : ExtendedDual D} {v v' : ExtendedWeyl D}
    (h : Represents D n v) (h' : Represents D n v') : v = v' := by
  have hr := h.1.trans h'.1.symm
  have he : extendedAut D v = extendedAut D v' :=
    action_faithful D (fun t => extendedSection_injective D ((h.2 t).symm.trans (h'.2 t)))
  rw [extendedAut_apply, extendedAut_apply, hr] at he
  exact SemidirectProduct.ext (Subtype.ext (mul_right_cancel he)) hr

private theorem represents_mul {n m : ExtendedDual D} {v w : ExtendedWeyl D}
    (h : Represents D n v) (k : Represents D m w) : Represents D (n * m) (v * w) := by
  refine ⟨congrArg₂ (· * ·) h.1 k.1, fun t => ?_⟩
  rw [map_mul, map_mul, MulAut.mul_apply, ← h.2, ← k.2]
  group

private theorem represents_one (n : ExtendedDual D) :
    Represents D n 1 ↔ n ∈ (extendedSection D).range := by
  constructor
  · rintro ⟨hr, h⟩
    have hr' : n.right = 1 := hr.symm
    have hc : n.left ∈ (dualSection D).range := by
      rw [← (compare_points D).2, Subgroup.mem_centralizer_iff]
      rintro _ ⟨t, rfl⟩
      have ht := h t
      rw [conjugate, hr', Subgroup.coe_one, map_one, MulAut.one_apply, map_one,
        map_one, MulAut.one_apply] at ht
      exact (mul_inv_eq_iff_eq_mul.mp (inl_injective ht)).symm
    obtain ⟨t, ht⟩ := hc
    exact ⟨t, SemidirectProduct.ext ht hr⟩
  · rintro ⟨t, rfl⟩
    refine ⟨rfl, fun s => ?_⟩
    rw [map_one, map_one, MulAut.one_apply, ← map_inv, ← map_mul, ← map_mul,
      mul_comm t s]
    exact congrArg (extendedSection D) (mul_inv_cancel_right s t)

/-- Send a normalizing element to the unique extended Weyl element with its
outer coordinate and conjugation action. -/
def quotient : extendedNormalizer D →* ExtendedWeyl D where
  toFun n := (exists_image D n).choose
  map_one' := unique D (exists_image D 1).choose_spec
    ((represents_one D 1).mpr (one_mem _))
  map_mul' n m := unique D (exists_image D (n * m)).choose_spec
    (represents_mul D (exists_image D n).choose_spec (exists_image D m).choose_spec)

theorem quotient_spec : IsDualWeylQuotient D (quotient D) := by
  have h (n : extendedNormalizer D) : Represents D n.val (quotient D n) :=
    (exists_image D n).choose_spec
  refine ⟨?_, ?_, fun n => (h n).1, fun n => (h n).2⟩
  · intro v
    obtain ⟨n, hn⟩ := exists_lift D v
    exact ⟨n, unique D (h n) hn⟩
  · intro n
    rw [← represents_one]
    exact ⟨fun he => he ▸ h n, unique D (h n)⟩

end DualNormalizer

/-- The normalizer of the complex dual torus modulo the torus realizes the
extended Weyl group of the original datum. -/
theorem dualNormalizer : DualNormalizerStatement :=
  fun D => ⟨DualNormalizer.quotient D, DualNormalizer.quotient_spec D⟩

end Langlands.Ngo
