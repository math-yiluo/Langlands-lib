import Langlands.Endoscopy.Weighted.AssociatedCocharacterWord
import Langlands.GroupScheme.Absolute.BorelPointContainmentWeights
import Langlands.GroupScheme.Lie.CocharacterGrading
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality
import Langlands.GroupScheme.Lie.Functoriality

/-! # The weights, Lie centralizer and rescaling of a diagonal word -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

universe u

namespace Langlands.Endoscopy.Weighted.GradedNilpotent.AssociatedConstruction

section WordsWeights

set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  {φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H}
  {i : ℤ} {z : Additive (lieKernel H K)}

def weightProj (φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H) (i : ℤ) :
    Module.End K (Additive (lieKernel H K)) :=
  (Finsupp.lapply (fun _ => i)).comp
    (splitTorus.universalAdjointCoefficients PUnit H (DynamicLie.torusHom K H φ))

theorem weightProj_eq (hz : z ∈ weightSpace φ (Gm.powerHom _ i)) (n : ℤ) :
    weightProj φ n z = if n = i then z else 0 :=
  DynamicLie.weightCoeffs_apply_of_mem K H φ z i n hz

omit [LocallyOfFiniteType H.X.hom] in
theorem adjoint_cocharacterValue (hz : z ∈ weightSpace φ (Gm.powerHom _ i)) (t : Kˣ) :
    adjoint H K (cocharacterValue φ t) z = ((t ^ i : Kˣ) : K) • z := by
  have hid : lieKernelMapLinear H (Algebra.ofId (CommRingCat.of K) K) z = z := by
    apply Additive.toMul.injective
    change lieKernelMap H (AlgHom.id (CommRingCat.of K) K) _ = _
    exact lieKernelMap_id H _
  have h := (mem_weightSpace.1 hz) K ((Gm.affinePointsEquiv (Spec.algebraMap K K)).symm t)
  rw [hid, SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom] at h
  erw [MulEquiv.apply_symm_apply] at h
  exact h

theorem weightProj_adjoint (φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H)
    (i : ℤ) (z : Additive (lieKernel H K)) (t : Kˣ) :
    weightProj φ i (adjoint H K (cocharacterValue φ t) z) =
      ((t ^ i : Kˣ) : K) • weightProj φ i z := by
  have hz : z ∈ ⨆ m : ℤ, weightSpace φ (Gm.powerHom _ m) := by
    rw [Lie.iSup_weightSpace_powerHom_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x => weightProj φ i
    (adjoint H K (cocharacterValue φ t) x) = ((t ^ i : Kˣ) : K) • weightProj φ i x)
    hz ?_ (by simp) ?_
  · intro j x hx
    rw [adjoint_cocharacterValue hx, map_smul, weightProj_eq hx]
    split <;> simp_all only [smul_zero]
  · intro x y hx hy
    rw [map_add, map_add, map_add, smul_add, hx, hy]

theorem mem_weight_of_adjoint [Infinite K]
    (h : ∀ t : Kˣ, adjoint H K (cocharacterValue φ t) z = ((t ^ i : Kˣ) : K) • z) :
    z ∈ weightSpace φ (Gm.powerHom _ i) := by
  have hproj (m : ℤ) (hne : m ≠ i) : weightProj φ m z = 0 := by
    obtain ⟨t, ht⟩ := BorelPointContainment.exists_unit_zpow_ne_one (k := K)
      (Set.finite_singleton (m - i))
    have ht' : ((t ^ i : Kˣ) : K) - ((t ^ m : Kˣ) : K) ≠ 0 := by
      intro he
      apply ht (m - i) rfl (sub_ne_zero.mpr hne)
      rw [zpow_sub, mul_inv_eq_one]
      exact Units.ext (sub_eq_zero.mp he).symm
    have he := weightProj_adjoint φ m z t
    rw [h t, map_smul, ← sub_eq_zero, ← sub_smul] at he
    exact (smul_eq_zero.mp he).resolve_left ht'
  rw [← DynamicLie.weightCoeffs_sum K H φ z]
  refine Submodule.finsuppSum_mem _ _ _ _ fun m _ => ?_
  by_cases hi : m PUnit.unit = i
  · rw [← hi]
    exact DynamicLie.weightCoeffs_mem K H φ z _
  · change weightProj φ (m PUnit.unit) z ∈ _
    rw [hproj _ hi]
    exact Submodule.zero_mem _

end WordsWeights

section WordCentralizer

set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [Infinite K] {H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  {φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H}
  {f g : K → Lie.AffinePoints H K}
  {X Y D z : Additive (lieKernel H K)}

theorem word_weights (hw : IsWeylWordCocharacter f g φ) (hp : 3 < ringChar K)
    (tr : IsSl2Triple D X Y) (hf : IsAdjointExponential X f) (hg : IsAdjointExponential Y g) :
    X ∈ weightSpace φ (Gm.powerHom _ 2) ∧ Y ∈ weightSpace φ (Gm.powerHom _ (-2)) := by
  constructor
  · apply mem_weight_of_adjoint
    intro t
    rw [(hw.2.2 t).1, map_mul, Module.End.mul_apply, ← weylWord_neg hw.1 hw.2.1,
      adjoint_word_upper hf hg hp tr, map_smul, adjoint_word_lower hf hg hp tr, smul_smul]
    norm_num
  · apply mem_weight_of_adjoint
    intro t
    rw [(hw.2.2 t).1, map_mul, Module.End.mul_apply, ← weylWord_neg hw.1 hw.2.1,
      adjoint_word_lower hf hg hp tr, map_smul, adjoint_word_upper hf hg hp tr, smul_smul]
    norm_num [zpow_neg, inv_pow]

theorem word_flip (hw : IsWeylWordCocharacter f g φ) {i : ℤ}
    (hz : z ∈ weightSpace φ (Gm.powerHom _ i)) :
    adjoint H K (weylWord f g 1) z ∈ weightSpace φ (Gm.powerHom _ (-i)) := by
  apply mem_weight_of_adjoint
  intro t
  let d := cocharacterValue φ t
  let w := weylWord f g 1
  have hinv : w * d * w⁻¹ = d⁻¹ := (hw.2.2 t).2.2
  have he : d * w = w * d⁻¹ := by
    rw [← inv_inj, mul_inv_rev, mul_inv_rev, inv_inv, ← hinv]; group
  have hz' : adjoint H K d⁻¹ z = ((t ^ (-i) : Kˣ) : K) • z := by
    have ha := congrArg (adjoint H K d⁻¹) (adjoint_cocharacterValue hz t)
    change adjoint H K d⁻¹ (adjoint H K d z) = _ at ha
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      map_smul] at ha
    conv => rhs; rw [ha, smul_smul, zpow_neg, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  change adjoint H K d (adjoint H K w z) = _
  rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply, hz', map_smul]

omit [Infinite K] in
theorem ad_pow_weight {i j : ℤ} (hX : X ∈ weightSpace φ (Gm.powerHom _ i))
    (hz : z ∈ weightSpace φ (Gm.powerHom _ j)) (n : ℕ) :
    (LieAlgebra.ad K _ X ^ n) z ∈ weightSpace φ (Gm.powerHom _ (n * i + j)) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply,
      show ((n + 1 : ℕ) : ℤ) * i + j = i + (n * i + j) by push_cast; ring, map_add]
    exact Lie.lie_mem_weightSpace_add φ hX ih

theorem centralizer_nonneg (hw : IsWeylWordCocharacter f g φ) (hp : 3 < ringChar K)
    (tr : IsSl2Triple D X Y) (hf : IsAdjointExponential X f) (hg : IsAdjointExponential Y g)
    {i : ℤ} (hi : i < 0) (hz : z ∈ weightSpace φ (Gm.powerHom _ i)) (hc : ⁅z,X⁆ = 0) : z = 0 := by
  obtain ⟨hX, hY⟩ := word_weights hw hp tr hf hg
  have he : adjoint H K (g (-1)) z = adjoint H K (f (-1)) (adjoint H K (weylWord f g 1) z) := by
    rw [weylWord, Units.val_one, inv_one, map_mul, Module.End.mul_apply,
      IsAdjointExponential.fixed hf (by omega) 1 z (by rw [← lie_skew, hc, neg_zero]),
      ← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← hf.1.2, neg_add_cancel, IsAdditiveCurve.zero hf.1, one_mul]
  have e := congrArg (weightProj φ i) he
  rw [IsAdjointExponential.apply hg, IsAdjointExponential.apply hf, map_sum, map_sum,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (show 0 < ringChar K by omega))] at e
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
      Module.End.one_apply, weightProj_eq hz, ↓reduceIte] at e
    rw [e]
    apply Finset.sum_eq_zero
    intro n _
    rw [map_smul, weightProj_eq (ad_pow_weight hX (word_flip hw hz) n), ite_eq_right (by omega), smul_zero]
  · intro n _ hn
    rw [map_smul, weightProj_eq (ad_pow_weight hY hz n), ite_eq_right (by omega), smul_zero]

end WordCentralizer

section WordAutomorphism

set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
  {φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H}
  {f g : K → Lie.AffinePoints H K}

theorem IsAdditiveCurve.scale (hf : IsAdditiveCurve f) (c : K) :
    IsAdditiveCurve (fun a => f (c * a)) :=
  ⟨IsPolynomialCurve.scale hf.1 c, fun a b => by simp only [mul_add, hf.2]⟩

theorem IsAdditiveCurve.post (hf : IsAdditiveCurve f) (α : H ⟶ H) :
    IsAdditiveCurve (fun a => f a ≫ α.hom.hom) := by
  refine ⟨?_, fun a b => by simp only [hf.2, MonObj.mul_comp]⟩
  obtain ⟨p, hp⟩ := hf.1
  refine ⟨p ≫ α.hom.hom, fun a => ?_⟩
  simp only [← hp]
  exact (Category.assoc _ p α.hom.hom).symm

theorem cocharacterValue_mul (φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H) (s t : Kˣ) :
    cocharacterValue φ (s * t) = cocharacterValue φ s * cocharacterValue φ t := by
  unfold cocharacterValue
  rw [map_mul, MonObj.mul_comp]

theorem IsWeylWordCocharacter.rescale (h : IsWeylWordCocharacter f g φ) (c : Kˣ) :
    IsWeylWordCocharacter (fun a => f ((c : K)⁻¹ * a)) (fun a => g ((c : K) * a)) φ := by
  refine ⟨IsAdditiveCurve.scale h.1 _, IsAdditiveCurve.scale h.2.1 _, fun t => ?_⟩
  have he (s : Kˣ) : weylWord (fun a => f ((c : K)⁻¹ * a)) (fun a => g ((c : K) * a)) s =
      cocharacterValue φ s * weylWord f g c⁻¹ := by
    have hv (t : Kˣ) : weylWord f g t = cocharacterValue φ t * weylWord f g 1 := by
      rw [(h.2.2 t).1, inv_mul_cancel_right]
    rw [hv c⁻¹, ← mul_assoc, ← cocharacterValue_mul, ← hv]
    simp only [weylWord, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv,
      mul_neg, mul_comm (s : K), mul_comm (s : K)⁻¹]
  have hone : cocharacterValue φ 1 = 1 := by rw [(h.2.2 1).1, mul_inv_cancel]
  rw [he, he, hone, one_mul]
  refine ⟨(mul_inv_cancel_right _ _).symm, fun a => ?_, ?_⟩
  · rw [(h.2.2 t).2.1, mul_left_comm]
  · have hv : weylWord f g c⁻¹ = cocharacterValue φ c⁻¹ * weylWord f g 1 := by
      rw [(h.2.2 c⁻¹).1, inv_mul_cancel_right]
    have hcomm : Commute (cocharacterValue φ c⁻¹) (cocharacterValue φ t) := by
      change _ * _ = _ * _
      rw [← cocharacterValue_mul, ← cocharacterValue_mul, mul_comm]
    rw [hv, mul_inv_rev, mul_assoc (cocharacterValue φ c⁻¹),
      ← mul_assoc _ (weylWord f g 1)⁻¹, mul_assoc (cocharacterValue φ c⁻¹),
      (h.2.2 t).2.2, hcomm.inv_right.eq, mul_inv_cancel_right]


theorem IsWeylWordCocharacter.post (h : IsWeylWordCocharacter f g φ) (α : H ⟶ H) :
    IsWeylWordCocharacter (fun a => f a ≫ α.hom.hom) (fun a => g a ≫ α.hom.hom) (φ ≫ α) := by
  refine ⟨IsAdditiveCurve.post h.1 α, IsAdditiveCurve.post h.2.1 α, fun t => ?_⟩
  have hex : cocharacterValue (φ ≫ α) t = cocharacterValue φ t ≫ α.hom.hom :=
    (Category.assoc _ _ _).symm
  rw [hex]
  obtain ⟨h1, h2, h3⟩ := h.2.2 t
  refine ⟨?_, fun a => ?_, ?_⟩
  · simpa only [weylWord, MonObj.mul_comp, GrpObj.inv_comp] using
      congrArg (fun x => x ≫ α.hom.hom) h1
  · simpa only [MonObj.mul_comp, GrpObj.inv_comp] using congrArg (fun x => x ≫ α.hom.hom) (h2 a)
  · simpa only [weylWord, MonObj.mul_comp, GrpObj.inv_comp] using
      congrArg (fun x => x ≫ α.hom.hom) h3

variable [IsAffineHom H.X.hom] {X : Additive (lieKernel H K)}

theorem post_exponential [IsAlgClosed K] (hR : RegularCurveAdRigidityStatement.{u})
    (hH : IsConnectedReductive H) (hp : 3 < ringChar K)
    (hf : IsAdjointExponential X f) (α : H ≅ H) (c : Kˣ)
    (hc : Lie.targetMapLinear α.hom K X = (c : K) • X) :
    (fun a => f a ≫ α.hom.hom.hom) = fun a => f ((c : K) * a) := by
  apply hR K H hH hp _ _ (IsAdditiveCurve.post hf.1 α.hom).1 (IsPolynomialCurve.scale hf.1.1 _)
  · rw [mul_zero, IsAdditiveCurve.zero hf.1, MonObj.one_comp]
  intro a
  apply LinearMap.ext
  intro y
  have hi := exponential_intertwine hf hf (RingHom.id K) c
    (Lie.targetMapLinear α.hom K).toAddMonoidHom (fun r x => map_smul (Lie.targetMapLinear α.hom K) r x)
    (fun x => by
      change Lie.targetMapLinear α.hom K ⁅X,x⁆ = (c : K) • ⁅X,Lie.targetMapLinear α.hom K x⁆
      rw [Lie.targetMapLinear_lie, hc, smul_lie]) a (Lie.targetMapLinear α.inv K y)
  have he : Lie.targetMapLinear α.hom K (Lie.targetMapLinear α.inv K y) = y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [lieKernelHomLinear_val, lieKernelHomLinear_val, Category.assoc, ← Grp.comp_hom_hom,
      Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  simp only [LinearMap.toAddMonoidHom_coe, lieKernelHomLinear_adjoint, he] at hi
  exact hi

theorem word_aut [IsAlgClosed K] (hR : RegularCurveAdRigidityStatement.{u})
    (hP : WordParabolicComparisonStatement.{u}) (hH : IsConnectedReductive H) (hp : 3 < ringChar K)
    (hf : IsAdjointExponential X f) (h : IsWeylWordCocharacter f g φ) (α : H ≅ H)
    (ha : ∃ c : Kˣ, Lie.targetMapLinear α.hom K X = (c : K) • X) :
    ∃ z ∈ (Dynamic.parabolic φ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of K)))),
      φ ≫ α.hom = φ ≫ (H.innerIso z).hom := by
  obtain ⟨c, hc⟩ := ha
  have he := IsWeylWordCocharacter.post (IsWeylWordCocharacter.rescale h c) α.hom
  have he' : (fun a => f ((c : K)⁻¹ * a) ≫ α.hom.hom.hom) = f := by
    funext a
    exact (congrFun (post_exponential hR hH hp hf α c hc) ((c : K)⁻¹ * a)).trans
      (congrArg f (mul_inv_cancel_left₀ c.ne_zero a))
  rw [he'] at he
  exact hP K H hH _ _ _ _ _ h he

end WordAutomorphism

end Langlands.Endoscopy.Weighted.GradedNilpotent.AssociatedConstruction
