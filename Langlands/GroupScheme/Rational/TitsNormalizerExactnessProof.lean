import Langlands.Group.CoxeterQuotientKernel
import Langlands.GroupScheme.Rational.LinkedRootOppositePairs
import Langlands.GroupScheme.Rational.PieceTorusCharacter
import Langlands.GroupScheme.Rational.RelativeWeylCoxeterProof
import Langlands.GroupScheme.Rational.RootFactorPairReflection
import Langlands.GroupScheme.Rational.StandardRelativeWeylGenerationReduction
import Langlands.GroupScheme.Rational.TitsBraidProof
import Langlands.GroupScheme.Rational.TitsNormalizerExactnessStatement
import Langlands.GroupScheme.Reductive.SplitBorelCell
import Langlands.GroupScheme.Reductive.SplitLeviGluingSimpleRoots
import Langlands.GroupScheme.RelativeLevi.SplitDominantFace

/-! # Exactness of the Tits normalizer sequence on field points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace SplitPinning

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G)

local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono

/-- The normalized rank-one Weyl product is the pinned normalizer point. -/
private theorem coe_titsNormalizerPoint_eq_w (a : p.base.support) :
    (p.titsNormalizerPoint a : rationalPoints G) =
      (p.normalizedSimpleRootParametrizations a).linked.pinnedData.w 1 := by
  let x := p.normalizedSimpleRootParametrizations a
  change x.reflectionRepresentative.point = x.linked.pinnedData.w 1
  rw [x.reflectionRepresentative_point,
    ← x.eq_oppositeFactorPair x.isOppositeFactorPair_unitPoint]
  simp only [Langlands.Algebra.RankOneRelation.Data.w, inv_one]
  change x.negPoint (-1) * x.unitPoint * x.negPoint (-1) =
    x.negPoint (-1) * x.linked.xpPoint 1 * x.negPoint (-1)
  rw [x.xpPoint_linked]
  rfl

/-- The square of a pinned lift is the simple coroot evaluated at `-1`. -/
private theorem titsNormalizerPoint_mul_self (a : p.base.support) :
    p.titsNormalizerPoint a * p.titsNormalizerPoint a =
      p.torusPointsToNormalizer (p.simpleCorootPoint a (-1)) := by
  apply Subtype.ext
  change (p.titsNormalizerPoint a : rationalPoints G) *
    (p.titsNormalizerPoint a : rationalPoints G) =
      rationalPoints.map p.inclusion (p.simpleCorootPoint a (-1))
  rw [p.coe_titsNormalizerPoint_eq_w, Langlands.Algebra.RankOneRelation.Data.w_one_mul_self]
  exact p.cocharacterPoint_eq_map (p.rootDatum.coroot a) (-1)

private theorem signSubgroup_eq_closure :
    p.titsSignSubgroupInNormalizer = Subgroup.closure
      (Set.range fun a : p.base.support => p.torusPointsToNormalizer (p.simpleCorootPoint a (-1))) := by
  rw [titsSignSubgroupInNormalizer, titsSignSubgroup, MonoidHom.map_closure, ← Set.range_comp']

private theorem signSubgroup_le_titsNormalizer :
    p.titsSignSubgroupInNormalizer ≤ p.titsNormalizer := by
  rw [p.signSubgroup_eq_closure, Subgroup.closure_le]
  rintro _ ⟨a, rfl⟩
  change p.torusPointsToNormalizer (p.simpleCorootPoint a (-1)) ∈ p.titsNormalizer
  rw [← p.titsNormalizerPoint_mul_self]
  exact p.titsNormalizer.mul_mem (p.titsNormalizerPoint_mem a) (p.titsNormalizerPoint_mem a)

private theorem simpleSign_mem (a : p.base.support) :
    p.torusPointsToNormalizer (p.simpleCorootPoint a (-1)) ∈ p.titsSignSubgroupInNormalizer :=
  ⟨p.simpleCorootPoint a (-1), (p.titsSignGenerator a).property, rfl⟩

open RealTorusSpace in
private theorem coroot_comp_normalizingAut (a b : p.base.support) :
    p.rootDatum.coroot b ≫ (normalizingAut p.inclusion (p.titsNormalizerPoint a)).hom =
      p.rootDatum.coroot b - p.rootDatum.pairing a b • p.rootDatum.coroot a := by
  let σ := normalizingAut p.inclusion (p.titsNormalizerPoint a)
  have hσ : characterAut σ = p.rootDatum.reflection a := p.weylAction_titsNormalizerPoint a
  change cocharacterAut σ (p.rootDatum.coroot b) = _
  rw [← RootPairing.coreflection_apply_coroot]
  apply p.rootDatum.flip.toPerfPair.injective
  apply LinearMap.ext
  intro χ
  change p.rootDatum.toLinearMap χ (cocharacterAut σ (p.rootDatum.coroot b)) =
    p.rootDatum.toLinearMap χ (p.rootDatum.coreflection a (p.rootDatum.coroot b))
  have h := latticePairing_aut σ (p.rootDatum.reflection a χ) (p.rootDatum.coroot b)
  rw [hσ, p.rootDatum.reflection_same, ← p.isRootDatum.1] at h
  rw [h]
  have e := LinearMap.congr_fun (LinearMap.congr_fun
    (p.rootDatum.reflection_dualMap_eq_coreflection a) (p.rootDatum.coroot b)) χ
  simpa using e

/-- Conjugation of a simple coroot sign by a pinned lift stays in the sign subgroup. -/
private theorem conj_simpleSign_mem (a b : p.base.support) :
    p.titsNormalizerPoint a * p.torusPointsToNormalizer (p.simpleCorootPoint b (-1)) *
      (p.titsNormalizerPoint a)⁻¹ ∈ p.titsSignSubgroupInNormalizer := by
  let n := p.titsNormalizerPoint a
  let s := p.torusPointsToNormalizer (p.simpleCorootPoint b (-1))
  let t := p.torusPointsToNormalizer (p.simpleCorootPoint a (-1))
  let c := -p.rootDatum.pairing a b
  have he : n * s * n⁻¹ = s * t ^ c := by
    apply Subtype.ext
    change (n : rationalPoints G) * rationalPoints.map p.inclusion (p.simpleCorootPoint b (-1)) *
      (n : rationalPoints G)⁻¹ =
      rationalPoints.map p.inclusion (p.simpleCorootPoint b (-1)) *
        rationalPoints.map p.inclusion (p.simpleCorootPoint a (-1)) ^ c
    rw [p.conj_map_inclusion, ← map_zpow, ← map_mul]
    congr 1
    let z := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm (-1 : kˣ)
    change (z ≫ (CommGroupScheme.groupHom (p.rootDatum.coroot b)).hom.hom) ≫
        (CommGroupScheme.groupHom (normalizingAut p.inclusion n).hom).hom.hom =
      (z ≫ (CommGroupScheme.groupHom (p.rootDatum.coroot b)).hom.hom) *
        (z ≫ (CommGroupScheme.groupHom (p.rootDatum.coroot a)).hom.hom) ^ c
    rw [← comp_groupHom_comp, p.coroot_comp_normalizingAut, sub_eq_add_neg, ← neg_smul,
      comp_groupHom_add, comp_groupHom_zsmul]
  change n * s * n⁻¹ ∈ p.titsSignSubgroupInNormalizer
  rw [he]
  exact p.titsSignSubgroupInNormalizer.mul_mem (p.simpleSign_mem b)
    (p.titsSignSubgroupInNormalizer.zpow_mem (p.simpleSign_mem a) c)

private theorem titsNormalizer_le_signNormalizer :
    p.titsNormalizer ≤ Subgroup.normalizer p.titsSignSubgroupInNormalizer := by
  rw [titsNormalizer, Subgroup.closure_le]
  rintro _ ⟨a, rfl⟩
  let n := p.titsNormalizerPoint a
  let H := p.titsSignSubgroupInNormalizer
  have hsquare : n * n ∈ H := by
    change p.titsNormalizerPoint a * p.titsNormalizerPoint a ∈ H
    rw [p.titsNormalizerPoint_mul_self]
    exact p.simpleSign_mem a
  have hmap : H.map (MulAut.conj n).toMonoidHom ≤ H := by
    change p.titsSignSubgroupInNormalizer.map (MulAut.conj n).toMonoidHom ≤ H
    rw [p.signSubgroup_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact p.conj_simpleSign_mem a b
  have hconj (z : normalizerPoints p.inclusion) (hz : z ∈ H) : n * z * n⁻¹ ∈ H :=
    hmap ⟨z, hz, rfl⟩
  apply (Subgroup.mem_normalizer_iff (H := H) (g := n)).mpr
  intro z
  refine ⟨hconj z, fun hz => ?_⟩
  have hc := H.mul_mem (H.mul_mem (H.inv_mem hsquare) (hconj _ hz)) hsquare
  have he : (n * n)⁻¹ * (n * (n * z * n⁻¹) * n⁻¹) * (n * n) = z := by group
  rwa [he] at hc

open Langlands.Aubert.General.RationalPointFamily in
/-- The pinning's base labels the simple relative roots of its positive cocharacter. -/
private def pinnedSimpleRootEquiv : p.base.support ≃ SimpleRoot p.inclusion p.positiveCocharacter := by
  classical
  let : Fintype p.rootIndex := Fintype.ofFinite _
  let : p.rootDatum.IsReduced := p.isReduced
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  have hs := Langlands.LinearAlgebra.RootDatumFaceBaseComparison.support_eq_baseOf_of_signs
    p.rootDatum p.base ((latticePairing p.torus).flip p.positiveCocharacter)
    p.latticePairing_root_positiveCocharacter_pos_iff
  exact (Equiv.subtypeEquivProp hs).trans
    (LeviGluing.simpleRootIndexEquiv p.inclusion p.rootDatum p.isRootDatum p.positiveCocharacter)

open Langlands.Aubert.General.RationalPointFamily in
/-- The actual Weyl quotient has a Coxeter system with the classes of the pinned lifts
as its simple generators. -/
private theorem exists_pinnedCoxeterSystem :
    ∃ (M : CoxeterMatrix p.base.support) (cs : CoxeterSystem M (relativeWeylGroup p.inclusion)),
      ∀ a, p.titsWeylProjection (p.titsNormalizerGenerator a) = cs.simple a := by
  let e := p.pinnedSimpleRootEquiv
  obtain ⟨hfin, _, M, cs, hcs⟩ := relativeWeylCoxeter k G p.isConnectedReductive p.torus
    p.inclusion (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus)
    p.positiveCocharacter p.isGenericCocharacter_positiveCocharacter
  let : Finite (relativeWeylGroup p.inclusion) := hfin
  refine ⟨M.reindex e.symm, cs.reindex e.symm, fun a => ?_⟩
  rw [CoxeterSystem.reindex_simple, Equiv.symm_symm]
  apply hcs.eq_simple_of_isRelativeReflection p.isSplitTorus (e a)
  let x := p.normalizedSimpleRootParametrizations a
  have h := x.oppositeFactorPair_spec.isRelativeReflection_of_flip p.inclusion p.isSplitTorus
    (p.root_mem_relativeRoots a) x.unitPoint_mem (by
      change weylAction p.inclusion (p.titsNormalizerPoint a) (p.rootDatum.root a) = _
      rw [p.weylAction_titsNormalizerPoint, RootPairing.reflection_apply_self])
  rw [p.titsWeylProjection_titsNormalizerGenerator]
  exact h

end SplitPinning

/-- For involutions the alternating braid of length `m` implies the product relation
with exponent `m`. -/
private theorem mul_pow_eq_one_of_braid {B H : Type*} [Group H]
    (f : B → H) (hs : ∀ a, f a * f a = 1) (a b : B) (m : ℕ)
    (hb : ((CoxeterSystem.alternatingWord a b m).map f).prod =
      ((CoxeterSystem.alternatingWord b a m).map f).prod) :
    (f a * f b) ^ m = 1 := by
  have cancel (n : ℕ) (i j : B) :
      ((CoxeterSystem.alternatingWord i j n).map f).prod * (f j * f i) ^ n =
        ((CoxeterSystem.alternatingWord j i n).map f).prod := by
    induction n generalizing i j with
    | zero => simp [CoxeterSystem.alternatingWord]
    | succ n ih =>
      simp only [CoxeterSystem.alternatingWord_succ, List.map_concat, List.prod_concat]
      have h : SemiconjBy (f i) (f j * f i) (f i * f j) := by
        unfold SemiconjBy
        rw [mul_assoc]
      calc
        _ = ((CoxeterSystem.alternatingWord j i n).map f).prod * (f i * (f j * f i) ^ n) := by
          rw [pow_succ']
          simp only [mul_assoc, ← mul_assoc (f j) (f j), hs j, one_mul]
        _ = _ := by rw [(h.pow_right n).eq, ← mul_assoc, ih j i]
  exact mul_left_cancel ((cancel m b a).trans (hb.trans (mul_one _).symm))

/-- Exactness of the Tits normalizer sequence on field points. -/
theorem titsNormalizerExactness : TitsNormalizerExactnessStatement.{u} := by
  intro k _ G _ p
  classical
  let K := p.titsNormalizer
  let H := p.titsSignSubgroupInNormalizer.subgroupOf K
  let : H.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer
    p.signSubgroup_le_titsNormalizer).mpr p.titsNormalizer_le_signNormalizer
  obtain ⟨M, cs, hsimple⟩ := p.exists_pinnedCoxeterSystem
  have hgen : Subgroup.closure (Set.range p.titsNormalizerGenerator) = ⊤ := by
    apply Subgroup.map_injective K.subtype_injective
    rw [MonoidHom.map_closure, ← Set.range_comp', Subgroup.map_top, K.range_subtype]
    rfl
  have hsurj : Function.Surjective p.titsWeylProjection := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← cs.subgroup_closure_range_simple, Subgroup.closure_le]
    exact fun _ ⟨a, ha⟩ => ⟨p.titsNormalizerGenerator a, (hsimple a).trans ha⟩
  have hsign : H ≤ p.titsWeylProjection.ker := by
    rintro ⟨n, hn⟩ hz
    obtain ⟨t, ht, he⟩ := Subgroup.mem_map.mp hz
    change p.torusPointsToNormalizer t = n at he
    change (QuotientGroup.mk n : relativeWeylGroup p.inclusion) = 1
    rw [← he]
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [Subgroup.mem_subgroupOf, p.coe_torusPointsToNormalizer, ← torusCentralizer_carrier_base]
    exact range_le_torusCentralizer p.inclusion _ (SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩)
  let f : p.base.support → K ⧸ H := fun a => QuotientGroup.mk' H (p.titsNormalizerGenerator a)
  have hsq (a : p.base.support) : f a * f a = 1 := by
    change (QuotientGroup.mk' H) (p.titsNormalizerGenerator a) *
      (QuotientGroup.mk' H) (p.titsNormalizerGenerator a) = 1
    rw [← map_mul]
    apply (QuotientGroup.eq_one_iff _).mpr
    change p.titsNormalizerPoint a * p.titsNormalizerPoint a ∈ p.titsSignSubgroupInNormalizer
    rw [p.titsNormalizerPoint_mul_self]
    exact p.simpleSign_mem a
  have hrel : M.IsLiftable f := by
    intro a b
    let m := p.titsBraidExponent a b
    have hb := (titsBraid k G p a b).2
    have hprod (w : List p.base.support) :
        K.subtype ((w.map p.titsNormalizerGenerator).prod) = (w.map p.titsNormalizerPoint).prod := by
      rw [map_list_prod, List.map_map]
      rfl
    have hb' : ((CoxeterSystem.alternatingWord a b m).map p.titsNormalizerGenerator).prod =
        ((CoxeterSystem.alternatingWord b a m).map p.titsNormalizerGenerator).prod := by
      apply K.subtype_injective
      rw [hprod, hprod]
      exact hb
    have hb'' : ((CoxeterSystem.alternatingWord a b m).map f).prod =
        ((CoxeterSystem.alternatingWord b a m).map f).prod := by
      simpa only [map_list_prod, List.map_map, f, Function.comp_def] using
        congrArg (QuotientGroup.mk' H) hb'
    have hp := mul_pow_eq_one_of_braid f hsq a b m hb''
    have hdvd : m ∣ M a b := by
      change orderOf (p.titsWeylProjection (p.titsNormalizerGenerator a) *
        p.titsWeylProjection (p.titsNormalizerGenerator b)) ∣ M a b
      rw [hsimple, hsimple]
      exact orderOf_dvd_of_pow_eq_one (cs.simple_mul_simple_pow a b)
    obtain ⟨d, hd⟩ := hdvd
    rw [hd, pow_mul, hp, one_pow]
  have hker := Langlands.Group.CoxeterQuotient.generatedBy_inf_ker_eq cs H
    p.titsNormalizerGenerator p.titsWeylProjection hsign hsimple hrel
  rw [Langlands.Group.CoxeterQuotient.generatedBy, hgen, sup_top_eq, top_inf_eq] at hker
  refine ⟨hsurj, ?_⟩
  rw [hker, Subgroup.map_subgroupOf_eq_of_le p.signSubgroup_le_titsNormalizer]

end Langlands.GroupScheme
