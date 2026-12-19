import Langlands.Endoscopy.Weighted.KostantPinning
import Langlands.Ngo.PrincipalGradingProof

/-! # The principal lowering vector in linked root coordinates -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.Lie Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}

/-- Independence in the cocharacter lattice determines all the coefficients. -/
theorem existsUnique_principalExpansion (p : SplitPinning G) : ∃! c, IsPrincipalExpansion p c := by
  obtain ⟨c, hc⟩ := principalCocharacter_expansion p
  refine ⟨c, hc, fun b hb => ?_⟩
  have hi : LinearIndependent ℤ (fun a : p.base.support => p.rootDatum.coroot a) :=
    p.base.linearIndepOn_coroot
  exact funext (Fintype.linearIndependent_iffₛ.mp hi b c (Eq.trans hb hc.symm))

/-- Evaluate the cocharacter equation on the unit tangent of the multiplicative group. -/
theorem IsPrincipalExpansion.tangent (hc : IsPrincipalExpansion p c) :
    ∑ a : p.base.support, (c a : k) • cocharacterLieVector
      (CommGroupScheme.groupHom (p.rootDatum.coroot a) ≫ p.inclusion) = principalH p := by
  let d : cocharacterLattice p.torus →+ Additive (lieKernel G k) :=
    AddMonoidHom.mk' (fun ν => cocharacterLieVector (CommGroupScheme.groupHom ν ≫ p.inclusion))
      (by
        intro ν ν₂
        apply Additive.toMul.injective
        apply Subtype.ext
        let z := (gmInfinitesimal (k := k) 1).val
        change z ≫ (CommGroupScheme.groupHom (ν + ν₂) ≫ p.inclusion).hom.hom =
          (z ≫ (CommGroupScheme.groupHom ν ≫ p.inclusion).hom.hom) *
          (z ≫ (CommGroupScheme.groupHom ν₂ ≫ p.inclusion).hom.hom)
        simp only [Grp.comp_hom_hom, ← Category.assoc, comp_groupHom_add, MonObj.mul_comp])
  unfold IsPrincipalExpansion at hc
  have hd := congrArg d hc
  simp only [Int.cast_smul_eq_zsmul]
  simp only [map_sum, map_zsmul] at hd
  exact hd

/-- A difference of distinct simple roots is a nonzero character outside the roots. -/
private theorem mixed_bracket_zero (a b : p.base.support) (hne : b ≠ a)
    {y : Additive (lieKernel G k)} (hy : y ∈ weightSpace p.inclusion (-p.rootDatum.root a)) :
    ⁅p.pinning.rootVector b, y⁆ = 0 := by
  have := p.isConnectedReductive.smooth
  have hw := lie_mem_weightSpace_add p.inclusion (p.pinning.rootVector_mem b) hy
  rw [← sub_eq_add_neg] at hw
  by_contra h
  apply p.base.sub_notMem_range_root b.property a.property
  rw [p.isRootDatum.2.1]
  refine ⟨sub_ne_zero.mpr fun e => hne (Subtype.ext (p.rootDatum.root.injective e)), ?_⟩
  intro hbot
  rw [hbot, Submodule.mem_bot] at hw
  exact h hw

/-- The diagonal brackets prescribe the lowering vector and force each summand to survive. -/
theorem IsPrincipalExpansion.lowering (hc : IsPrincipalExpansion p c)
    (hk : GoodCharacteristic k p.base) (y : p.base.support → Additive (lieKernel G k))
    (hy : ∀ a : p.base.support, y a ∈ weightSpace p.inclusion (-p.rootDatum.root a))
    (hb : ∀ a : p.base.support, ⁅p.pinning.rootVector a, y a⁆ = (c a : k) • cocharacterLieVector
      (CommGroupScheme.groupHom (p.rootDatum.coroot a) ≫ p.inclusion)) :
    (∑ a, y a) = principalMinus p ∧ ∀ a, y a ≠ 0 := by
  classical
  obtain ⟨ht, hf, g, _⟩ := principalGrading k G p hk
  have hgrade : (∑ a, y a) ∈ principalGrade p (-1) := by
    let := p.rootDatum.indexNeg
    apply Submodule.sum_mem
    intro a _
    have h := rootWeightSpace_le_principalGrade p (-a.val)
    rw [p.base.height_reflectionPerm_self, p.base.height_one_of_mem_support a.property] at h
    exact h (by simpa using hy a)
  have hsum : ⁅principalPlus p, ∑ a, y a⁆ = principalH p := by
    rw [lie_sum, ← hc.tangent]
    apply Finset.sum_congr rfl
    intro a ha
    rw [principalPlus, sum_lie, Finset.sum_eq_single_of_mem a ha, hb]
    exact fun b _ hba => mixed_bracket_zero a b hba (hy a)
  have heq : (∑ a, y a) = principalMinus p := by
    apply sub_eq_zero.mp
    refine Submodule.disjoint_def.mp (g.disjoint_ker_raise hk.sl2_bound
      (by decide : (-1 : ℤ) < 0)) _ (Submodule.sub_mem _ hgrade hf) ?_
    change ⁅principalPlus p, (∑ a, y a) - principalMinus p⁆ = 0
    rw [lie_sub, hsum, ht.2.2.2.2.1, sub_self]
  refine ⟨heq, ?_⟩
  intro a ha
  have he := rootWeightSpace_le_principalGrade p a.val (p.pinning.rootVector_mem a)
  rw [p.base.height_one_of_mem_support a.property] at he
  apply p.pinning.rootVector_ne_zero a
  refine Submodule.disjoint_def.mp (g.disjoint_ker_lower hk.sl2_bound zero_lt_one) _ he ?_
  change ⁅principalMinus p, p.pinning.rootVector a⁆ = 0
  rw [← lie_skew, ← heq, lie_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ a),
    ha, lie_zero, neg_zero]
  exact fun b _ hba => mixed_bracket_zero b a (Ne.symm hba) (hy b)

section Rescaling

variable {T : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G}
  {xp xm : Ga k ⟶ G}

omit [IsAffineHom G.X.hom] in
private theorem equivariant_scale {χ : characterLattice T}
    (h : VectorGroup.IsTorusEquivariant i xp χ) (s : k) :
    VectorGroup.IsTorusEquivariant i (scaleHom s ≫ xp) χ := by
  intro Z t x
  change _ * rootPoint (scaleHom s ≫ xp) Z x * _ =
    rootPoint (scaleHom s ≫ xp) Z (VectorGroup.charValue χ Z t * x)
  rw [rootPoint_scaleHom, rootPoint_scaleHom, mul_left_comm (baseScalar Z s)
    (VectorGroup.charValue χ Z t)]
  exact h Z t _

omit [IsAffineHom G.X.hom] in
/-- Reciprocal rescaling preserves the product of the two additive coordinates. -/
private theorem relation_scale {ν : cocharacterLattice T} {Z : Over (Spec (CommRingCat.of k))}
    (h : RootCell.RelationOver i ν xp xm Z) {s : k} (hs : s ≠ 0) :
    RootCell.RelationOver i ν (scaleHom s⁻¹ ≫ xp) (scaleHom s ≫ xm) Z := by
  intro a b a' b' u hu ha hb
  have cr (t : k) (x : Z ⟶ (Ga k).X) :
      RootCell.crd (x ≫ (scaleHom t).hom.hom) = baseScalar Z t * RootCell.crd x := by
    rw [comp_scaleHom, RootCell.crd, VectorGroup.coordinates_scalarPoint]
  simp only [RootCell.RelationAt, Grp.comp_hom_hom, ← Category.assoc a, ← Category.assoc b,
    ← Category.assoc a', ← Category.assoc b']
  refine h _ _ _ _ u ?_ ?_ ?_
  · rw [cr, cr, mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul, hu]
  · rw [cr, cr, ha, mul_left_comm]
  · rw [cr, cr, hb, mul_left_comm]

end Rescaling

local instance : IsAffineHom (Ga k).X.hom := VectorGroup.isAffineHom_groupScheme _ 1

/-- Every linked family with the prescribed positive tangents gives the same negative sum. -/
theorem KostantRootMaps.sum_neg (r : KostantRootMaps p c) (hc : IsPrincipalExpansion p c)
    (hk : GoodCharacteristic k p.base) :
    ∑ a : p.base.support, targetMapLinear (r.neg a) k (gaEpsilon k) = principalMinus p := by
  have := p.isConnectedReductive.smooth
  refine (hc.lowering hk _ (fun a => LinkedRoots.tangent_mem (r.neg_weight a)) ?_).1
  intro a
  rw [← r.tangent a, smul_lie, LinkedRoots.bracket_eq (r.relation a)]

/-- The product scalar is nonzero even when the initial bracket normalization does
not give a priori nonvanishing of the positive scalar. -/
private theorem product_ne_zero (hc : IsPrincipalExpansion p c) (hk : GoodCharacteristic k p.base)
    (d : p.base.support → k) (Y : p.base.support → Additive (lieKernel G k))
    (hy : ∀ a : p.base.support, Y a ∈ weightSpace p.inclusion (-p.rootDatum.root a))
    (hb : ∀ a : p.base.support, ⁅d a • p.pinning.rootVector a, Y a⁆ =
      cocharacterLieVector (CommGroupScheme.groupHom (p.rootDatum.coroot a) ≫ p.inclusion)) :
    ∀ a, (c a : k) * d a ≠ 0 := by
  let y (a : p.base.support) := ((c a : k) * d a) • Y a
  have hm (a : p.base.support) : y a ∈ weightSpace p.inclusion (-p.rootDatum.root a) :=
    Submodule.smul_mem _ _ (hy a)
  have he (a : p.base.support) : ⁅p.pinning.rootVector a, y a⁆ = (c a : k) • cocharacterLieVector
      (CommGroupScheme.groupHom (p.rootDatum.coroot a) ≫ p.inclusion) := by
    unfold y
    rw [mul_smul, lie_smul, lie_smul, ← smul_lie, hb]
  intro a hzero
  apply (hc.lowering hk y hm he).2 a
  unfold y
  rw [hzero, zero_smul]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 2600000 in
/-- Start with arbitrary linked pairs. Before dividing, the lowering argument detects
both the principal coefficient and the scalar relating the positive tangent to the pinning. -/
theorem IsPrincipalExpansion.rootMaps (hc : IsPrincipalExpansion p c)
    (hk : GoodCharacteristic k p.base) :
    (∀ a, IsUnit (c a : k)) ∧ Nonempty (KostantRootMaps p c) := by
  classical
  have := p.isConnectedReductive.smooth
  choose xp xm hp hm hrel using fun a : p.base.support => p.hasRootRankOneRelations a
  have hex (a : p.base.support) : ∃ d : k,
      d • p.pinning.rootVector a = targetMapLinear (xp a) k (gaEpsilon k) := by
    obtain ⟨d, hd⟩ := (p.pinning.trivialization a).surjective
      ⟨_, LinkedRoots.tangent_mem (hp a)⟩
    exact ⟨d, (p.pinning.trivialization_apply_val a d).symm.trans (congrArg Subtype.val hd)⟩
  choose d hd using hex
  let s (a : p.base.support) := (c a : k) * d a
  have hs : ∀ a, s a ≠ 0 := by
    refine product_ne_zero hc hk d (fun a => targetMapLinear (xm a) k (gaEpsilon k))
      (fun a => LinkedRoots.tangent_mem (hm a)) ?_
    intro a
    rw [hd]
    exact LinkedRoots.bracket_eq (hrel a)
  refine ⟨fun a => isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (hs a)), ⟨?_⟩⟩
  refine ⟨fun a => scaleHom (s a)⁻¹ ≫ xp a, fun a => scaleHom (s a) ≫ xm a,
    fun a => equivariant_scale (hp a) _, fun a => equivariant_scale (hm a) _,
    fun a Z => relation_scale (hrel a Z) (hs a), ?_⟩
  intro a
  rw [targetMap_scaleHom_comp_gaEpsilon, ← hd, smul_comm (c a : k), ← mul_smul (c a : k) (d a)]
  exact inv_smul_smul₀ (hs a) _

/-- In good characteristic the principal expansion gives the required linked root maps. -/
theorem kostantPinning : KostantPinningStatement.{u} := by
  intro k _ G _ p hk
  refine ⟨existsUnique_principalExpansion p, ?_⟩
  intro c hc
  obtain ⟨hu, hr⟩ := hc.rootMaps hk
  exact ⟨hu, hr, fun r => r.sum_neg hc hk⟩

end Langlands.Endoscopy.Weighted
