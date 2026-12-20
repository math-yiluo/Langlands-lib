import Langlands.Endoscopy.Weighted.KostantCorrection
import Langlands.GroupScheme.Reductive.LocalSplitWeylFamily
import Langlands.GroupScheme.Reductive.LocalWeylNormalizationField
import Langlands.GroupScheme.Reductive.LinkedRootSpecialLinearHom
import Langlands.GroupScheme.Rational.RootActionWeights
import Langlands.Ngo.ToralRootPrimeProof

/-! # The simple normalizer point and its Gauss factorization -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.LinkedRootParametrization
open Langlands.GroupScheme.RankOneRootCellRelation (cu cu_neg charValue_eq_cu)
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.KostantTransition

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

section Algebra
variable {R H : Type*} [CommRing R] [Group H] (A B : R → H) (D : Rˣ → H)
    (addA : ∀ x y, A (x+y) = A x * A y) (addB : ∀ x y, B (x+y) = B x * B y)
    (rel : ∀ x y (v : Rˣ), v.val = 1 + x*y →
      A x * B y = B ((v⁻¹).val * y) * D v * A ((v⁻¹).val * x))

include addB rel in
private theorem triple (v : Rˣ)
    (scale : D v * B (-1) * (D v)⁻¹ = B ((v⁻¹).val ^ 2 * (-1))) :
    B (-(v⁻¹).val) * A v.val * B (-(v⁻¹).val) = D v * (B (-1) * A 1 * B (-1)) := by
  have e := rel v.val (1 - (v⁻¹).val) v (by rw [mul_sub, mul_one, Units.mul_inv]; ring)
  rw [Units.inv_mul] at e
  rw [mul_inv_eq_iff_eq_mul] at scale
  calc
    _ = B (-(v⁻¹).val) * (A v.val * B (1 - (v⁻¹).val)) * B (-1) := by
      rw [mul_assoc, mul_assoc, mul_assoc, ← addB, show 1 - (v⁻¹).val + -1 = -(v⁻¹).val by ring]
    _ = _ := by
      rw [e, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← addB,
        show -(v⁻¹).val + (v⁻¹).val * (1 - (v⁻¹).val) = (v⁻¹).val ^ 2 * (-1) by ring,
        ← scale]
      simp only [mul_assoc]

include addA addB rel in
private theorem braid (v : Rˣ) (hv : v.val = 2) (na : ∀ x, A (-x) = (A x)⁻¹)
    (nb : ∀ x, B (-x) = (B x)⁻¹) :
    A 1 * B (-1) * A 1 = B (-1) * A 1 * B (-1) := by
  have hp := congrArg Inv.inv (rel 1 1 v (by rw [hv]; ring))
  have hm := congrArg Inv.inv (rel (-1) (-1) v (by rw [hv]; ring))
  simp only [mul_neg_one, mul_one, mul_inv_rev, ← na, ← nb, neg_neg] at hp hm
  have half : (v⁻¹).val + (v⁻¹).val = 1 := by
    rw [← mul_two, ← hv, Units.inv_mul]
  have key : A 1 * (B (-1) * A (-1)) = B 1 * A 1 * B (-1) := by
    rw [hp, hm, ← mul_assoc, ← addA, show 1 + -(v⁻¹).val = (v⁻¹).val by linear_combination -half,
      mul_assoc, mul_assoc, ← addB, show (v⁻¹).val + -1 = -(v⁻¹).val by linear_combination half]
  rw [na, ← mul_assoc, mul_inv_eq_iff_eq_mul] at key
  rw [nb 1] at key ⊢
  rw [mul_assoc (B 1)⁻¹]
  exact (show A 1 * (B 1)⁻¹ * A 1 = (B 1)⁻¹ * (B 1 * A 1 * (B 1)⁻¹ * A 1) by group).trans
    (congrArg ((B 1)⁻¹ * ·) key.symm)

end Algebra

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
  (r : KostantRootMaps p c) (a : p.base.support)


theorem pairing_two : latticePairing p.torus (p.rootDatum.root a) (p.rootDatum.coroot a) = 2 := by
  rw [← p.isRootDatum.1]
  exact p.rootDatum.root_coroot_two a

section
variable (Z : Over (Spec (CommRingCat.of k)))

private theorem gauss (x y : Γ(Z.left, ⊤)) (v : Γ(Z.left, ⊤)ˣ) (hv : v.val = 1 + x*y) :
    rootPoint (r.pos a) Z x * rootPoint (r.neg a) Z y =
    rootPoint (r.neg a) Z ((v⁻¹).val * y) * cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a) v *
      rootPoint (r.pos a) Z ((v⁻¹).val * x) := by
  let q := VectorGroup.scalarPoint (CommRingCat.of k) Z
  have h (b : Γ(Z.left, ⊤)) : RootCell.crd (q b) = b := by
    rw [RootCell.crd, VectorGroup.coordinates_scalarPoint]
  exact r.relation a Z (q x) (q y) (q ((v⁻¹).val * x)) (q ((v⁻¹).val * y)) v (by rwa [h, h]) (by rw [h, h]) (by rw [h, h])

private theorem scaled_word (v : Γ(Z.left, ⊤)ˣ) :
    rootPoint (r.neg a) Z (-(v⁻¹).val) * rootPoint (r.pos a) Z v.val *
      rootPoint (r.neg a) Z (-(v⁻¹).val) =
    cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a) v *
      G.constantPoint (weylPoint (r.pos a) (r.neg a)) Z := by
  rw [constantPoint_weylPoint]
  apply triple (rootPoint (r.pos a) Z) (rootPoint (r.neg a) Z)
    (cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a)) (rootPoint_add _ _) (gauss r a Z) v
  have h := r.neg_weight a Z ((Gm.pointsEquiv _ Z).symm v ≫
    (CommGroupScheme.groupHom (p.rootDatum.coroot a)).hom.hom) (-1)
  rw [charValue_eq_cu, cu_neg, cu_cocharacterAt, pairing_two, zpow_two, mul_inv,
    Units.val_mul, ← sq] at h
  simp only [Category.assoc] at h
  exact h

private theorem conjugates (t : Z ⟶ p.torus.X) :
    let n := G.constantPoint (weylPoint (r.pos a) (r.neg a)) Z
    n * (t ≫ p.inclusion.hom.hom) * n⁻¹ =
      (t ≫ (CommGroupScheme.groupHom (𝟙 p.torus - p.rootDatum.root a ≫
        p.rootDatum.coroot a)).hom.hom) ≫ p.inclusion.hom.hom := by
  intro n
  let v := cu (p.rootDatum.root a) t
  let d := cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a) v
  let x := t ≫ p.inclusion.hom.hom
  have ht : x * n * x⁻¹ = d * n := by
    refine Eq.trans ?_ (scaled_word r a Z v)
    have hp := r.pos_weight a Z t 1
    have hm := r.neg_weight a Z t (-1)
    rw [charValue_eq_cu, mul_one] at hp
    rw [charValue_eq_cu, cu_neg, mul_neg_one] at hm
    unfold n x
    rw [constantPoint_weylPoint]
    unfold rootPoint v
    rw [← hm, ← hp]
    group
  have he : (t ≫ (CommGroupScheme.groupHom (𝟙 p.torus - p.rootDatum.root a ≫
        p.rootDatum.coroot a)).hom.hom) ≫ p.inclusion.hom.hom = d⁻¹ * x := by
    have hneg : t ≫ (CommGroupScheme.groupHom (-(p.rootDatum.root a ≫ p.rootDatum.coroot a))).hom.hom =
        (t ≫ (CommGroupScheme.groupHom (p.rootDatum.root a ≫ p.rootDatum.coroot a)).hom.hom)⁻¹ :=
      congrArg Additive.toMul ((evalPoint t).map_neg _)
    rw [sub_eq_neg_add, comp_groupHom_add, hneg, comp_groupHom_comp,
      show (CommGroupScheme.groupHom (𝟙 p.torus)).hom.hom = 𝟙 p.torus.X from rfl,
      Category.comp_id, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]
    unfold d v cu x
    rw [cocharacterPointAt_apply, MulEquiv.symm_apply_apply]
  rw [he]
  change n * x * n⁻¹ = d⁻¹ * x
  rw [mul_inv_eq_iff_eq_mul] at ht
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, ht, ← mul_assoc, inv_mul_cancel_left]

end

theorem normalizes : IsNormalizingPoint p.inclusion (weylPoint (r.pos a) (r.neg a))
    (latticeReflectionIso (p.rootDatum.root a) (p.rootDatum.coroot a) (pairing_two a)) := by
  apply Grp.hom_ext
  have h := conjugates r a _ (𝟙 _)
  dsimp only at h
  rw [Category.id_comp, Category.id_comp, ← GroupScheme.comp_innerIso_hom] at h
  exact h

theorem simple_eq (hc : GoodCharacteristic k p.base) :
    r.simpleLift a = G.constantPoint (weylPoint (r.pos a) (r.neg a)) ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) := by
  let v := Units.map (secMap k).toMonoidHom (Units.mk0 2 (hc.two_ne_zero a))
  have hv : v.val = 2 := map_ofNat (secMap k) 2
  simp only [KostantRootMaps.simpleLift, simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint,
    map_neg, map_one, constantPoint_weylPoint]
  let Z := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  exact braid (rootPoint (r.pos a) Z) (rootPoint (r.neg a) Z)
    (cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a))
    (rootPoint_add _ _) (rootPoint_add _ _) (gauss r a Z) v hv
    (rootPoint_neg _ _) (rootPoint_neg _ _)

theorem simple_factor (hc : GoodCharacteristic k p.base) (t : kˣ) :
    simpleRootPoint (r.neg a) (t : k)⁻¹ *
      ((cartanCoroot p a t ≫ p.inclusion.hom.hom) * r.simpleLift a) =
    simpleRootPoint (r.pos a) t * simpleRootPoint (r.neg a) (-(t : k)⁻¹) := by
  let v := Units.map (secMap k).toMonoidHom t
  have h : cartanCoroot p a t ≫ p.inclusion.hom.hom =
      cocharacterPointAt ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) p.inclusion (p.rootDatum.coroot a) v := by
    rw [cartanCoroot, Category.assoc]
    rfl
  rw [h, simple_eq r a hc, ← scaled_word]
  simp only [simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint, map_neg]
  have hv : (secMap k) (t : k)⁻¹ = (v⁻¹).val := by
    rw [← Units.val_inv_eq_inv_val]
    unfold v
    rw [← map_inv]
    rfl
  change rootPoint (r.neg a) ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) ((secMap k) (t : k)⁻¹) * _ =
    rootPoint (r.pos a) ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) v.val * rootPoint (r.neg a) ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) (-((secMap k) (t : k)⁻¹))
  rw [hv, rootPoint_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

end Langlands.Endoscopy.Weighted.KostantTransition
