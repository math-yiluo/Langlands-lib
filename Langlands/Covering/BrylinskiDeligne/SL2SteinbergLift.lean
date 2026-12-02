import Langlands.Covering.BrylinskiDeligne.TypeARankOneSteinbergPresentationProof
import Langlands.Covering.BrylinskiDeligne.SL2SteinbergCocycleProof
import Langlands.Covering.KazhdanPatterson.TypeASteinberg
import Langlands.GroupScheme.SL2CentralExtension.Matrices
import Mathlib.Tactic.FieldSimp

/-! # Root lifts in Matsumoto's `SL₂` extension -/

namespace Langlands.Covering.BrylinskiDeligne.SteinbergCocycle

open Langlands.GroupScheme.SL2CentralExtension
open Langlands.NormalizedTwoCocycle.Extension
open Langlands.KazhdanPatterson

attribute [local instance] Langlands.trivialCoefficientAction

variable {F A : Type*} [Field F] [CommGroup A] (c : SteinbergCocycle F A)

local notation "χ" => sl2BruhatUnit
local notation "σ" => c.sl2CentralTwoCocycle
local notation "sec" => sectionMap σ

private theorem bruhatUnit_upper (t : F) : χ (Mat.x t) = 1 := by
  apply Units.ext
  rw [coe_sl2BruhatUnit_of_eq_zero _ (Mat.x_10 _), Mat.x_11, Units.val_one]

private theorem bruhatUnit_upper_mul (g : Mat.SL2 F) (t : F) :
    χ (Mat.x t * g) = χ g := by
  have h10 : (Mat.x t * g) 1 0 = g 1 0 := by simp
  have h11 : (Mat.x t * g) 1 1 = g 1 1 := by simp
  apply Units.ext
  by_cases hg : g 1 0 = 0
  · rw [coe_sl2BruhatUnit_of_eq_zero _ (h10.trans hg), h11,
      coe_sl2BruhatUnit_of_eq_zero _ hg]
  · rw [coe_sl2BruhatUnit_of_ne_zero _ (h10 ▸ hg), h10,
      coe_sl2BruhatUnit_of_ne_zero _ hg]

private theorem bruhatUnit_mul_upper (g : Mat.SL2 F) (t : F) :
    χ (g * Mat.x t) = χ g := by
  have h10 : (g * Mat.x t) 1 0 = g 1 0 := by simp
  apply Units.ext
  by_cases hg : g 1 0 = 0
  · rw [coe_sl2BruhatUnit_of_eq_zero _ (h10.trans hg), coe_sl2BruhatUnit_of_eq_zero _ hg]
    simp [hg]
  · rw [coe_sl2BruhatUnit_of_ne_zero _ (h10 ▸ hg), h10,
      coe_sl2BruhatUnit_of_ne_zero _ hg]

private theorem bruhatUnit_weyl (a : Fˣ) : χ (Mat.w a) = -a⁻¹ := by
  have h10 := Mat.w_10 a
  apply Units.ext
  rw [coe_sl2BruhatUnit_of_ne_zero _ (h10 ▸ neg_ne_zero.mpr a⁻¹.ne_zero),
    h10, Units.val_neg]

private theorem bruhatUnit_diagonal (a : Fˣ) : χ (Mat.h a) = a⁻¹ := by
  apply Units.ext
  rw [coe_sl2BruhatUnit_of_eq_zero _ (Mat.h_10 _), Mat.h_11]

private theorem weyl_neg (a : Fˣ) : Mat.w (-a) = (Mat.w a)⁻¹ := by
  apply Mat.ext' <;> simp [Mat.w_00, Mat.w_01, Mat.w_10, Mat.w_11]

private theorem weyl_mul_weyl_negOne (a : Fˣ) : Mat.w a * Mat.w (-1) = Mat.h a := by
  rw [weyl_neg (1 : Fˣ), Mat.w_mul_w_one_inv]

private theorem section_mul_eq (g h : Mat.SL2 F) (hz : c.sl2Factor g h = 1) :
    sec g * sec h = sec (g * h) := by
  rw [sectionMap_mul, c.sl2CentralTwoCocycle_apply, hz, map_one, one_mul]

private theorem cocycle_neg_right (b : Fˣ) : c b (-b) = 1 := by
  simpa only [one_mul, mul_one, c.one_right] using (c.neg_mul_right b 1).symm

private theorem sl2Factor_upper_left (g : Mat.SL2 F) (t : F) :
    c.sl2Factor (Mat.x t) g = 1 := by
  simp only [sl2Factor_apply, bruhatUnit_upper, bruhatUnit_upper_mul, c.one_left,
    inv_one, one_mul, c.cocycle_neg_right]

private theorem sl2Factor_upper_right (g : Mat.SL2 F) (t : F) :
    c.sl2Factor g (Mat.x t) = 1 := by
  simp only [sl2Factor_apply, bruhatUnit_upper, bruhatUnit_mul_upper, c.one_right,
    inv_one, mul_one, c.neg_inv_right]

private theorem sl2Factor_lower_weyl (a : Fˣ) (t : F) :
    c.sl2Factor (Mat.y t) (Mat.w a) = 1 := by
  have h10 : (Mat.y t * Mat.w a) 1 0 = (Mat.w a) 1 0 := by simp [Mat.w_00]
  have hw : (Mat.w a) 1 0 ≠ 0 := by simp [Mat.w_10]
  have hχ : χ (Mat.y t * Mat.w a) = χ (Mat.w a) := by
    apply Units.ext
    rw [coe_sl2BruhatUnit_of_ne_zero _ (h10 ▸ hw), h10,
      coe_sl2BruhatUnit_of_ne_zero _ hw]
  let v := χ (Mat.y t)
  let b := χ (Mat.w a)
  have hfactor : c b (-(v⁻¹ * b)) = c v b := by
    rw [mul_comm v⁻¹ b, ← c.neg_mul_right]
    simpa only [_root_.inv_inv] using c.inv_swap b v⁻¹
  rw [sl2Factor_apply, hχ, hfactor, inv_mul_cancel]

private theorem weyl_mul_upper (a : Fˣ) (t : F) :
    Mat.w a * Mat.x t = Mat.y (-((a : F) ^ 2)⁻¹ * t) * Mat.w a := by
  apply Mat.ext' <;> simp [Mat.w_00, Mat.w_01, Mat.w_10, Mat.w_11,
    Units.val_inv_eq_inv_val]
  field_simp [a.ne_zero]

private theorem section_weyl_mul_upper (a : Fˣ) (t : F) :
    sec (Mat.w a) * sec (Mat.x t) =
      sec (Mat.y (-((a : F) ^ 2)⁻¹ * t)) * sec (Mat.w a) := by
  rw [c.section_mul_eq _ _ (c.sl2Factor_upper_right _ _),
    c.section_mul_eq _ _ (c.sl2Factor_lower_weyl _ _), weyl_mul_upper]

private theorem section_upper_add (s t : F) :
    sec (Mat.x s) * sec (Mat.x t) = sec (Mat.x (s + t)) := by
  rw [c.section_mul_eq _ _ (c.sl2Factor_upper_left _ _), Mat.x_add]

private theorem section_lower_eq_conj (t : F) :
    sec (Mat.y t) = MulAut.conj (sec (Mat.w (1 : Fˣ))) (sec (Mat.x (-t))) := by
  symm
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  simpa using c.section_weyl_mul_upper 1 (-t)

private theorem section_lower_add (s t : F) :
    sec (Mat.y s) * sec (Mat.y t) = sec (Mat.y (s + t)) := by
  simp only [c.section_lower_eq_conj, ← map_mul, c.section_upper_add, ← neg_add]

private theorem section_upper_weyl (a : Fˣ) :
    sec (Mat.x (a : F)) * sec (Mat.y (-(a : F)⁻¹)) * sec (Mat.x (a : F)) =
      sec (Mat.w a) := by
  rw [c.section_mul_eq _ _ (c.sl2Factor_upper_left _ _),
    c.section_mul_eq _ _ (c.sl2Factor_upper_right _ _)]
  congr 1
  apply Mat.ext' <;> simp [Mat.w_00, Mat.w_01, Mat.w_10, Mat.w_11,
    Units.val_inv_eq_inv_val, a.ne_zero]

private theorem section_lower_weyl (a : Fˣ) :
    sec (Mat.y (a : F)) * sec (Mat.x (-(a : F)⁻¹)) * sec (Mat.y (a : F)) =
      sec (Mat.w (-a⁻¹)) := by
  have hw : Mat.y (a : F) * Mat.x (-(a : F)⁻¹) * Mat.y (a : F) = Mat.w (-a⁻¹) := by
    simp only [Mat.w, Units.val_inv_eq_inv_val, Units.val_neg, inv_neg, _root_.inv_inv, neg_neg]
  have hc : c.sl2Factor (Mat.y (a : F) * Mat.x (-(a : F)⁻¹)) (Mat.y (a : F)) = 1 := by
    have hχ : χ (Mat.y (a : F)) = a := by
      apply Units.ext
      rw [coe_sl2BruhatUnit_of_ne_zero _ (by simp), Mat.y_10]
    have hsign : c a (-1) = c a a := by simpa using c.neg_mul_right a (-1)
    rw [sl2Factor_apply, bruhatUnit_mul_upper, hχ, hw, bruhatUnit_weyl]
    simp only [inv_neg, _root_.inv_inv, neg_neg, inv_mul_cancel, hsign]
  rw [c.section_mul_eq _ _ (c.sl2Factor_upper_right _ _), c.section_mul_eq _ _ hc, hw]

private theorem cocycle_diag_eq_inv_pair (a : Fˣ) : c a a = c a a⁻¹ := by
  have h₁ := c.neg_mul_right a (-1)
  have h₂ := c.neg_mul_right a a⁻¹
  simp only [mul_neg, mul_one, neg_neg] at h₁
  rw [mul_inv_cancel] at h₂
  exact h₁.symm.trans h₂.symm

private theorem cocycle_diag_mul (a b : Fˣ) :
    c a a * c b b = c a b * c b a * c (a * b) (a * b) := by
  have h₁ := congrArg Additive.ofMul (c.cocycle a b b⁻¹)
  have h₂ := congrArg Additive.ofMul (c.cocycle (a * b) b⁻¹ a⁻¹)
  rw [mul_inv_cancel, c.one_right, one_mul, ← c.cocycle_diag_eq_inv_pair] at h₁
  rw [mul_inv_cancel_right, ← mul_inv_rev, ← c.cocycle_diag_eq_inv_pair,
    ← c.cocycle_diag_eq_inv_pair, ← c.inv_inv b a] at h₂
  apply Additive.ofMul.injective
  simp only [ofMul_mul] at h₁ h₂ ⊢
  linear_combination (norm := abel) h₂ - h₁

private theorem sl2Factor_weyl_negOne (a : Fˣ) :
    c.sl2Factor (Mat.w a) (Mat.w (-1)) = c a a := by
  rw [sl2Factor_apply, weyl_mul_weyl_negOne, bruhatUnit_weyl, bruhatUnit_weyl,
    bruhatUnit_diagonal]
  simp only [inv_neg, inv_one, neg_neg, c.one_right, one_mul, mul_one, _root_.inv_inv]
  rw [c.cocycle_diag_eq_inv_pair]
  simpa only [_root_.inv_inv] using (c.inv_inv a a⁻¹).symm

private theorem sl2Factor_diagonal (a b : Fˣ) :
    c.sl2Factor (Mat.h a) (Mat.h b) = (c b a)⁻¹ := by
  rw [sl2Factor_apply, ← Mat.h_mul, bruhatUnit_diagonal, bruhatUnit_diagonal,
    bruhatUnit_diagonal, ← c.inv_inv a b, _root_.inv_inv]
  have hshift : -((a * b)⁻¹ * (-(a * b⁻¹))) = (b⁻¹) ^ 2 := by
    simp only [mul_neg, neg_neg, mul_inv_rev]
    group
  rw [c.neg_mul_right _ (-(a * b⁻¹)), hshift, inv_pow, ← c.inv_inv (a * b) (b ^ 2),
    ← c.squareSymbol_apply, c.squareSymbol.map_mul_left, c.squareSymbol_apply,
    c.square_right_eq_div a b, c.squareSymbol_apply, c.square_right_eq_div b b,
    div_self', mul_one, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel, one_mul]

private theorem section_weyl_neg (a : Fˣ) : sec (Mat.w (-a)) = (sec (Mat.w a))⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  have hw : Mat.w (-a) * Mat.w a = 1 := by rw [weyl_neg, inv_mul_cancel]
  have hu : χ (Mat.w a) = -χ (Mat.w (-a)) := by
    simp only [bruhatUnit_weyl, inv_neg, neg_neg]
  have hc : c.sl2Factor (Mat.w (-a)) (Mat.w a) = 1 := by
    rw [sl2Factor_apply, hw, sl2BruhatUnit_one, c.one_left, hu, c.cocycle_neg_right,
      inv_one, one_mul]
  rw [c.section_mul_eq _ _ hc, hw]
  rfl

private theorem section_weyl_conj_lower (a : Fˣ) (t : F) :
    sec (Mat.w (-a⁻¹)) * sec (Mat.y t) * sec (Mat.w a⁻¹) =
      sec (Mat.x (-((a : F) ^ 2)⁻¹ * t)) := by
  have ht : -(((↑a⁻¹ : F) ^ 2)⁻¹) * (-((a : F) ^ 2)⁻¹ * t) = t := by
    rw [Units.val_inv_eq_inv_val, inv_pow, _root_.inv_inv, ← mul_assoc, neg_mul_neg,
      mul_inv_cancel₀ (pow_ne_zero _ a.ne_zero), one_mul]
  have he := c.section_weyl_mul_upper a⁻¹ (-((a : F) ^ 2)⁻¹ * t)
  rw [ht] at he
  rw [c.section_weyl_neg, mul_assoc, ← he, inv_mul_cancel_left]

local notation "D" => typeASteinbergData 1
local notation "α₀" => TypeARoot.simple (m := 1) 0

private theorem rootPoint_upper (t : F) : typeARootPoint α₀ t = Mat.x t := by
  apply Mat.ext' <;> simp [typeARootPoint, Matrix.SpecialLinearGroup.transvection_coe,
    TypeARoot.simple]

private theorem rootPoint_lower (t : F) : typeARootPoint (α₀).opposite t = Mat.y t := by
  apply Mat.ext' <;> simp [typeARootPoint, Matrix.SpecialLinearGroup.transvection_coe,
    TypeARoot.simple, TypeARoot.opposite]

private noncomputable abbrev rootSection (α : TypeARoot 2) (t : F) : (σ).Extension :=
  sec (typeARootPoint α t)

private theorem rootSection_weyl_upper (a : Fˣ) :
    (D).weylWord c.rootSection α₀ a = sec (Mat.w a) := by
  change sec (typeARootPoint α₀ (a : F)) * sec (typeARootPoint (α₀).opposite (-(a : F)⁻¹)) *
    sec (typeARootPoint α₀ (a : F)) = _
  rw [rootPoint_upper, rootPoint_lower, c.section_upper_weyl]

private theorem rootSection_weyl_lower (a : Fˣ) :
    (D).weylWord c.rootSection (α₀).opposite a = sec (Mat.w (-a⁻¹)) := by
  change sec (typeARootPoint (α₀).opposite (a : F)) * sec (typeARootPoint α₀ (-(a : F)⁻¹)) *
    sec (typeARootPoint (α₀).opposite (a : F)) = _
  rw [rootPoint_upper, rootPoint_lower, c.section_lower_weyl]

private theorem rootSection_satisfiesSteinberg :
    (D).SatisfiesSteinbergRelations c.rootSection := by
  constructor
  · intro α s t
    rcases Langlands.Covering.BrylinskiDeligne.TypeARankOne.root_eq_positive_or_opposite α with rfl | rfl
    · simpa only [rootSection, rootPoint_upper] using c.section_upper_add s t
    · simpa only [rootSection, rootPoint_lower] using c.section_lower_add s t
  · intro α a t
    rcases Langlands.Covering.BrylinskiDeligne.TypeARankOne.root_eq_positive_or_opposite α with rfl | rfl
    · change (D).weylWord c.rootSection α₀ a * sec (typeARootPoint α₀ t) *
        (D).weylWord c.rootSection α₀ (-a) =
          sec (typeARootPoint (α₀).opposite (-((a : F) ^ (-2 : ℤ)) * t))
      rw [c.rootSection_weyl_upper, c.rootSection_weyl_upper, rootPoint_upper, rootPoint_lower,
        zpow_neg, zpow_ofNat, c.section_weyl_mul_upper, c.section_weyl_neg, mul_inv_cancel_right]
    · change (D).weylWord c.rootSection (α₀).opposite a * sec (typeARootPoint (α₀).opposite t) *
        (D).weylWord c.rootSection (α₀).opposite (-a) =
          sec (typeARootPoint α₀ (-((a : F) ^ (-2 : ℤ)) * t))
      rw [c.rootSection_weyl_lower, c.rootSection_weyl_lower, rootPoint_upper, rootPoint_lower,
        zpow_neg, zpow_ofNat, inv_neg, neg_neg, c.section_weyl_conj_lower]

/-- The standard Steinberg generators lift to their sections in Matsumoto's `SL₂` extension. -/
noncomputable def sl2SteinbergLift : TypeASteinbergGroup 1 F →* (σ).Extension :=
  SteinbergGroup.evaluate D c.rootSection c.rootSection_satisfiesSteinberg

@[simp] theorem sl2SteinbergLift_rootGenerator (α : TypeARoot 2) (t : F) :
    c.sl2SteinbergLift (SteinbergGroup.rootGenerator D α t) = sec (typeARootPoint α t) :=
  SteinbergGroup.evaluate_rootGenerator _ _ _ _ _

theorem projection_comp_sl2SteinbergLift :
    (projection σ).comp c.sl2SteinbergLift = typeASteinbergProjection 1 F := by
  apply SteinbergGroup.hom_ext
  intro α t
  rw [MonoidHom.comp_apply, c.sl2SteinbergLift_rootGenerator, projection_sectionMap,
    typeASteinbergProjection_rootGenerator]

private theorem rootSection_torus (a : Fˣ) :
    (D).torusWord c.rootSection α₀ a = inl σ (c a a) * sec (Mat.h a) := by
  rw [SteinbergPresentationData.torusWord, c.rootSection_weyl_upper, c.rootSection_weyl_upper,
    sectionMap_mul, c.sl2CentralTwoCocycle_apply, c.sl2Factor_weyl_negOne,
    weyl_mul_weyl_negOne]

private theorem rootSection_torus_mul (a b : Fˣ) :
    (D).torusWord c.rootSection α₀ a * (D).torusWord c.rootSection α₀ b =
      inl σ (c a b) * (D).torusWord c.rootSection α₀ (a * b) := by
  have hc : c a a * c b b * (c b a)⁻¹ = c a b * c (a * b) (a * b) := by
    calc
      _ = (c a b * c (a * b) (a * b)) * (c b a * (c b a)⁻¹) := by
        rw [c.cocycle_diag_mul a b]
        ac_rfl
      _ = _ := by rw [mul_inv_cancel, mul_one]
  rw [c.rootSection_torus, c.rootSection_torus, c.rootSection_torus]
  apply NormalizedTwoCocycle.Extension.ext
  · have htriv (g : Mat.SL2 F) (d : A) : g • d = d := rfl
    simp only [mul_left, inl_left, sectionMap_left, mul_right, inl_right, sectionMap_right, htriv,
      one_mul, mul_one, NormalizedTwoCocycle.one_left]
    rwa [c.sl2CentralTwoCocycle_apply, c.sl2Factor_diagonal]
  · simp only [mul_right, inl_right, sectionMap_right, one_mul, Mat.h_mul]

/-- Under the lift, the torus defect at the positive simple root is the included cocycle value. -/
theorem sl2SteinbergLift_torusDefect (a b : Fˣ) :
    c.sl2SteinbergLift (SteinbergGroup.torusDefect D α₀ a b) = inl σ (c a b) := by
  rw [SteinbergPresentationData.map_torusDefectWord]
  simp only [c.sl2SteinbergLift_rootGenerator, SteinbergPresentationData.torusDefectWord,
    c.rootSection_torus_mul, mul_inv_cancel_right]

/-- The restriction of the root lift to the matrix projection kernel, in coefficient
coordinates. -/
noncomputable def sl2SteinbergKernelMap : (typeASteinbergProjection 1 F).ker →* A where
  toFun g := (c.sl2SteinbergLift g).left
  map_one' := by
    simp only [Subgroup.coe_one, map_one, NormalizedTwoCocycle.Extension.one_left]
  map_mul' g h := by
    have right_eq_one (k : (typeASteinbergProjection 1 F).ker) :
        (c.sl2SteinbergLift k).right = 1 :=
      (DFunLike.congr_fun c.projection_comp_sl2SteinbergLift k.val).trans k.property
    simp only [Subgroup.coe_mul, map_mul, mul_left, right_eq_one, one_smul,
      NormalizedTwoCocycle.one_left, mul_one]

@[simp] theorem sl2SteinbergKernelMap_torusDefect (a b : Fˣ) :
    c.sl2SteinbergKernelMap
      ⟨SteinbergGroup.torusDefect D α₀ a b, typeASteinbergProjection_torusDefect α₀ a b⟩ =
      c a b := by
  change (c.sl2SteinbergLift (SteinbergGroup.torusDefect D α₀ a b)).left = _
  rw [c.sl2SteinbergLift_torusDefect, inl_left]

end Langlands.Covering.BrylinskiDeligne.SteinbergCocycle

namespace Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2

open Langlands.KazhdanPatterson

variable (F : Type*) [Field F]

/-- The map from the rank-one matrix projection kernel obtained by using the universal
Steinberg cocycle as the coefficient system. -/
noncomputable def fromSL2Kernel :
    (typeASteinbergProjection 1 F).ker →* SymplecticSteinbergK2 F :=
  (universalCocycle F).sl2SteinbergKernelMap

@[simp] theorem fromSL2Kernel_torusDefect (a b : Fˣ) :
    fromSL2Kernel F
      ⟨SteinbergGroup.torusDefect (typeASteinbergData 1) (TypeARoot.simple 0) a b,
        typeASteinbergProjection_torusDefect (TypeARoot.simple 0) a b⟩ = symbol a b :=
  (universalCocycle F).sl2SteinbergKernelMap_torusDefect a b

end Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2
