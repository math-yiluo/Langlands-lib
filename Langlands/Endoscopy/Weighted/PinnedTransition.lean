import Langlands.Endoscopy.Weighted.KostantCorrectionChamber

/-! # A simple transition for an arbitrary pinned lowering element -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.LinkedRootParametrization
open Langlands.GroupScheme.RankOneRootCellRelation (cu cu_neg charValue_eq_cu)
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Weighted.PinnedTransition
open KostantTransition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6000

section Algebra
variable {R H : Type*} [CommRing R] [Group H] (A B : R → H) (D : Rˣ → H)
    (addB : ∀ x y, B (x+y) = B x * B y)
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

end Algebra

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
  (r : KostantRootMaps p c) (a : p.base.support)

local instance : p.rootDatum.IsReduced := p.isReduced
local notation "X" => characterLattice p.torus

/-- The rank-one normalizing element, in the negative-positive-negative order. -/
def representative : Lie.AffinePoints G k :=
  G.constantPoint (weylPoint (r.pos a) (r.neg a))
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))

/-- The transition associated with a nonzero simple root value. -/
def step (t : kˣ) : Lie.AffinePoints G k :=
  (cartanCoroot p a t ≫ p.inclusion.hom.hom) * representative r a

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

end

theorem factor (t : kˣ) :
    simpleRootPoint (r.neg a) (t : k)⁻¹ *
      step r a t =
    simpleRootPoint (r.pos a) t * simpleRootPoint (r.neg a) (-(t : k)⁻¹) := by
  let v := Units.map (secMap k).toMonoidHom t
  have h : cartanCoroot p a t ≫ p.inclusion.hom.hom =
      cocharacterPointAt ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) p.inclusion (p.rootDatum.coroot a) v := by
    rw [cartanCoroot, Category.assoc]
    rfl
  rw [step, representative, h, ← scaled_word]
  simp only [simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint, map_neg]
  have hv : (secMap k) (t : k)⁻¹ = (v⁻¹).val := by
    rw [← Units.val_inv_eq_inv_val]
    unfold v
    rw [← map_inv]
    rfl
  change rootPoint (r.neg a) ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) ((secMap k) (t : k)⁻¹) * _ =
    rootPoint (r.pos a) ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) v.val * rootPoint (r.neg a) ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) (-((secMap k) (t : k)⁻¹))
  rw [hv, rootPoint_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
theorem translate (z : RegularCartan p) :
    ∃ z' : RegularCartan p, z'.x = z.x.comp (toralAction k p.rootDatum (RootPairing.weylGroup.ofIdx p.rootDatum a)) ∧
      adjoint G k (step r a (z.value a))
        z'.vector = z.vector := by
  let σ := latticeReflectionIso (p.rootDatum.root a) (p.rootDatum.coroot a) (pairing_two a)
  let ζ := Lie.targetMap (CommGroupScheme.groupHom σ.inv) k z.ξ
  have ht : IsToralTangent ζ (z.x.comp (toralAction k p.rootDatum (RootPairing.weylGroup.ofIdx p.rootDatum a))) := by
    intro χ
    rw [AlgHom.comp_apply, toralAction_linear, reflected_character, z.tangent, Lie.characterValue_comp]
    rfl
  have hr (i : p.rootIndex) : (z.x.comp (toralAction k p.rootDatum (RootPairing.weylGroup.ofIdx p.rootDatum a)))
      (toralLinear k (p.rootDatum.root i)) ≠ 0 := by
    rw [AlgHom.comp_apply, toralAction_linear]
    change z.x (toralLinear k ((RootPairing.weylGroup.ofIdx p.rootDatum a).val • p.rootDatum.root i)) ≠ 0
    rw [← RootPairing.Equiv.root_indexEquiv_eq_smul]
    exact z.regular _
  refine ⟨⟨ζ, _, ht, hr⟩, rfl, ?_⟩
  have he : toralVector p ζ = adjoint G k (representative r a)⁻¹ (toralVector p z.ξ) := by
    rw [representative, ← G.constantPoint_inv]
    exact CameralValues.toralVector_targetMap (normalizes r a).inv z.ξ
  change adjoint G k _ (toralVector p ζ) = toralVector p z.ξ
  rw [step, he, ← Module.End.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one,
    toralVector_fixed]

private theorem reflected_coroot (a : p.base.support) (i : p.rootIndex) :
    p.rootDatum.coroot i ≫ (𝟙 p.torus - p.rootDatum.root a ≫ p.rootDatum.coroot a) =
      p.rootDatum.coroot (p.rootDatum.reflectionPerm a i) := by
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
    eq_gmEndEquiv_zsmul k (p.rootDatum.coroot i ≫ p.rootDatum.root a),
    Preadditive.zsmul_comp, Category.id_comp, ← latticePairing_apply, ← p.isRootDatum.1,
    RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot]
  rfl

theorem conjugate_coroot (i : p.rootIndex) (t : kˣ) :
    representative r a * (cartanCoroot p i t ≫ p.inclusion.hom.hom) * (representative r a)⁻¹ =
      cartanCoroot p (p.rootDatum.reflectionPerm a i) t ≫ p.inclusion.hom.hom := by
  rw [representative, (normalizes r a).conj_comp]
  unfold cartanCoroot
  rw [← comp_groupHom_comp, latticeReflectionIso_hom, reflected_coroot]

private theorem depth_neg_iff (i : p.rootIndex) :
    0 < depth p (-p.rootDatum.root i) ↔ p.base.IsPos i := by
  change 0 < latticePairing p.torus (-p.rootDatum.root i) (-p.positiveCocharacter) ↔ _
  rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg,
    p.latticePairing_root_positiveCocharacter_pos_iff]

private theorem reflected_depth (i : p.rootIndex) (hi : p.base.IsPos i) (hne : i ≠ a.val) :
    0 < depth p (p.rootDatum.reflection a (-p.rootDatum.root i)) := by
  rw [map_neg, ← RootPairing.root_reflectionPerm, depth_neg_iff]
  exact hi.reflectionPerm a.property hne

private theorem positive_reflection (α : X) (hr : α ∈ roots p.inclusion)
    (hd : 0 < depth p α) (hw : 0 < wall a α) : 0 < depth p (p.rootDatum.reflection a α) := by
  rw [← p.isRootDatum.2.1] at hr
  obtain ⟨i, hi⟩ := hr
  have he : α = -p.rootDatum.root (p.rootDatum.reflectionPerm i i) := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg, hi]
  rw [he] at hd hw ⊢
  apply reflected_depth a _ ((depth_neg_iff _).mp hd)
  intro h
  rw [h, wall_zero] at hw
  exact lt_irrefl _ hw

private theorem negative {α : X} (hd : 0 < depth p α) {g : Lie.AffinePoints G k}
    (hg : g ∈ (RelativeRoot.subgroup p.inclusion α).carrier _) : g ∈ kostantUMinus p := by
  rw [kostantUMinus, SplitPinning.positiveGm, ← groupHom_neg_comp_eq_oppositeCocharacter]
  exact RelativeRoot.subgroup_le_dynamicUnipotent p.inclusion (-p.positiveCocharacter)
    (a := α) hd _ hg

theorem root_common (t : kˣ) (α : X)
    (hr : α ∈ roots p.inclusion) (hd : 0 < depth p α) (hw : 0 < wall a α)
    {g : Lie.AffinePoints G k} (hg : g ∈ (RelativeRoot.subgroup p.inclusion α).carrier _) :
    g ∈ common p (step r a t) := by
  refine mem_common.mpr ⟨negative hd hg, negative (positive_reflection a α hr hd hw) ?_⟩
  let x := cartanCoroot p a t ≫ p.inclusion.hom.hom
  have hx : x ∈ (SubgroupFunctor.range p.inclusion).carrier _ :=
    SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
  have hxg := RelativeRoot.subgroup_isNormalizedBy_range p.inclusion α _ _ _
    (Subgroup.inv_mem _ hx) hg
  rw [inv_inv] at hxg
  let σ := latticeReflectionIso (p.rootDatum.root a) (p.rootDatum.coroot a) (pairing_two a)
  let n := weylPoint (r.pos a) (r.neg a)
  have h := RelativeRoot.comp_mem_subgroup_of_transport σ.symm (G.innerIso n⁻¹).hom
    (normalizes r a).inv α hxg
  rw [GroupScheme.comp_innerIso_hom, G.constantPoint_inv, inv_inv] at h
  have he : p.rootDatum.reflection a α = characterLattice.congr σ.symm α := reflected_character a α
  rw [he, step, representative, mul_inv_rev]
  simpa only [mul_assoc, x, n] using h


end Langlands.Endoscopy.Weighted.PinnedTransition
