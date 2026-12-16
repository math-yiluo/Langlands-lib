import Langlands.Covering.KazhdanPatterson.KPAffineOrderReduction

/-! # Intertwining a constant-weight affine character -/

noncomputable section
namespace Langlands.KazhdanPatterson
open AffineGeneric GeneralLinear LevelZero ValuativeRel
open GeneralLinear.Iwasawa (IsUniformizingElement)

/-- Equality of the character values wherever the two conjugate subgroups meet. -/
def KPIntertwines {G : Type*} [Group G] (H : Subgroup G) (f : G → ℂ) (g : G) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, a * g = g * b → f a = f b

theorem KPIntertwines.inv_mul {G : Type*} [Group G] {H : Subgroup G} {f : G → ℂ} {g : G}
    (hg : KPIntertwines H f g) (x : G) (hx : ∀ a ∈ H, x * a * x⁻¹ ∈ H ∧ f (x * a * x⁻¹) = f a) :
    KPIntertwines H f (x⁻¹ * g) := by
  intro a ha b hb hab
  rw [← (hx a ha).2]
  apply hg _ (hx a ha).1 b hb
  rw [mul_assoc, mul_assoc, hab, ← mul_assoc, mul_inv_cancel_left]

variable {F : Type*} [Field F] [ValuativeRel F] {m : ℕ} {ϖ : Fˣ}
local notation "G" => GeneralLinear (m+1) F

namespace KPIntertwines

private theorem scale_mem {g : G} (hg : IsIwahoriOrder g.val)
    (h : ∀ i j, resOf (g i i) = resOf (g j j)) (s : Fin (m+1)) (hs : resOf (g s s) ≠ 0) :
    ∃ z : Fˣ, scalar z⁻¹ * g ∈ iwahoriRadical m := by
  have hval := val_eq_one_of_resOf_ne_zero (hg s s).1 hs
  let z := Units.mk0 (g s s) (fun he => hs (by rw [he, resOf_zero]))
  have hz : valuation F ((z : F)⁻¹) ≤ 1 := by rw [map_inv₀, show valuation F (z : F) = 1 from hval, inv_one]
  have hr : IsIwahoriRadical (g.val - (z : F) • (1 : Matrix (Fin (m+1)) (Fin (m+1)) F)) := by
    intro i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hji : i = j
    · subst j
      rw [Matrix.one_apply_eq, mul_one, sub_eq_add_neg]
      have hneg : valuation F (-(z : F)) ≤ 1 := by rw [Valuation.map_neg]; exact hval.le
      have hl := (valuation F).map_add_le (hg i i).1 hneg
      refine ⟨hl, fun _ => (resOf_eq_zero_iff hl).mp ?_⟩
      rw [resOf_add (hg i i).1 hneg, resOf_neg (show valuation F (z : F) ≤ 1 from hval.le), h i s]
      exact add_neg_cancel _
    · rw [Matrix.one_apply_ne hji, mul_zero, sub_zero]
      exact ⟨(hg i j).1, fun hle => (hg i j).2 (lt_of_le_of_ne hle (Ne.symm hji))⟩
  obtain ⟨y, hy, he⟩ := exists_mem_iwahoriRadical_coe_eq (hr.smul hz)
  have hey : y = scalar z⁻¹ * g := by
    apply Units.ext
    rw [he, smul_sub, inv_smul_smul₀ z.ne_zero, add_sub_cancel]
    ext i j
    rw [kpAffineRotation.scalar_entry, Units.val_inv_eq_inv_val, Matrix.smul_apply, smul_eq_mul]
  exact ⟨z, hey ▸ hy⟩

private theorem equal_of_character {ψ : AddChar (Residue F) ℂ} (hψ : ψ ≠ 1)
    {t a b : Residue F} (ht : t ≠ 0) (h : ∀ x, ψ (t * (a * x)) = ψ (t * (x * b))) : a = b := by
  by_contra hab
  apply hψ
  apply AddChar.eq_one_iff.mpr
  intro y
  let x := y / (t * (a-b))
  have he : t * (a * x) + -(t * (x * b)) = y := by
    calc
      _ = x * (t * (a-b)) := by ring
      _ = y := div_mul_cancel₀ y (mul_ne_zero ht (sub_ne_zero.mpr hab))
  calc
    ψ y = ψ (t * (a * x) + -(t * (x * b))) := congrArg ψ he.symm
    _ = 1 := by rw [AddChar.map_add_eq_mul, h x, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ψ : AddChar (Residue F) ℂ} {t : Residue F} {g : GeneralLinear (m+1) F}

private theorem adjacent (hϖ : IsUniformizingElement (valuation F) ϖ) (hψ : ψ ≠ 1) (ht : t ≠ 0)
    (hg : IsIwahoriOrder g.val)
    (h : KPIntertwines (iwahoriRadical m) (affineGenericTest ϖ ψ (fun _ => t)) g)
    (s : Fin (m+1)) : resOf (g.val s s) = resOf (g.val (finRotate (m+1) s) (finRotate (m+1) s)) := by
  apply equal_of_character hψ ht
  intro x
  obtain ⟨c,hc,hx⟩ := exists_resOf_eq x
  let Y := Matrix.single s (finRotate (m+1) s) ((weight ϖ s)⁻¹ * c)
  have hY : IsIwahoriRadical Y := isIwahoriRadical_single hϖ s hc
  obtain ⟨a, ha, hea⟩ := exists_mem_iwahoriRadical_coe_eq (hg.mul_radical hY)
  obtain ⟨b, hb, heb⟩ := exists_mem_iwahoriRadical_coe_eq (hY.mul_order hg)
  have hab : a * g = g * b := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hea, heb, add_mul, mul_add, one_mul, mul_one, mul_assoc]
  have he := h a ha b hb hab
  simp only [affineGenericTest_apply, testFunction_of_mem ϖ ψ _ ha, testFunction_of_mem ϖ ψ _ hb,
    affineForm, groupCoord, hea, heb, add_sub_cancel_left, coord_order_mul hϖ hg hY,
    coord_mul_order hϖ hY hg] at he
  simp only [Y, coord_single, hx] at he
  simpa [ite_mul, mul_ite] using he

private theorem diagonal (hϖ : IsUniformizingElement (valuation F) ϖ) (hψ : ψ ≠ 1) (ht : t ≠ 0)
    (hg : IsIwahoriOrder g.val)
    (h : KPIntertwines (iwahoriRadical m) (affineGenericTest ϖ ψ (fun _ => t)) g) :
    ∀ i j, resOf (g.val i i) = resOf (g.val j j) := by
  have hc (i : Fin (m+1)) : resOf (g.val 0 0) = resOf (g.val i i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have he : finRotate (m+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      exact ih.trans (he ▸ h.adjacent hϖ hψ ht hg i.castSucc)
  exact fun i j => (hc i).symm.trans (hc j)

end KPIntertwines

/-- Every intertwiner of the constant nonzero affine character is a product
of a scalar, a nonnegative power of the cyclic rotation and a radical element. -/
def KPAffineIntertwiningStatement : Prop :=
  ∀ {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {m : ℕ} {ϖ : Fˣ} {ψ : AddChar (Residue F) ℂ} {t : Residue F},
    IsUniformizingElement (valuation F) ϖ → ψ ≠ 1 → t ≠ 0 →
    ∀ g : GeneralLinear (m+1) F,
    KPIntertwines (iwahoriRadical m) (affineGenericTest ϖ ψ (fun _ => t)) g →
    ∃ (z : Fˣ) (k : ℕ) (u : GeneralLinear (m+1) F),
      u ∈ iwahoriRadical m ∧ g = scalar z * (kpAffineRotation m ϖ ^ k * u)

theorem kpAffineIntertwining : KPAffineIntertwiningStatement := by
  intro F _ _ _ _ m ϖ ψ t hϖ hψ ht g hg
  obtain ⟨z,k,hy,s,hs⟩ := kpAffineOrderReduction hϖ g
  let R := kpAffineRotation m ϖ
  let y := R⁻¹ ^ k * (scalar z * g)
  have hy' (j : ℕ) : KPIntertwines (iwahoriRadical m) (affineGenericTest ϖ ψ (fun _ => t))
      (R⁻¹ ^ j * (scalar z * g)) := by
    induction j with
    | zero =>
      rw [pow_zero, one_mul, ← inv_inv (scalar z : GeneralLinear (m+1) F)]
      apply hg.inv_mul
      intro a ha
      have he : a * (scalar z : GeneralLinear (m+1) F) = scalar z * a :=
        Subgroup.mem_center_iff.mp (scalarToCenter z).property a
      rw [inv_inv, mul_assoc, he, inv_mul_cancel_left]
      exact ⟨ha,rfl⟩
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      apply ih.inv_mul
      intro a ha
      have he := (kpAffineRotation_properties m hϖ).2 a ha
      exact ⟨he.1, he.2 ψ t⟩
  obtain ⟨w, hw⟩ := KPIntertwines.scale_mem hy ((hy' k).diagonal hϖ hψ ht hy) s hs
  refine ⟨z⁻¹ * w, k, scalar w⁻¹ * y, hw, ?_⟩
  have he : R ^ k * scalar w⁻¹ = scalar w⁻¹ * R ^ k :=
    Subgroup.mem_center_iff.mp (scalarToCenter w⁻¹).property _
  change g = scalar (z⁻¹ * w) * (R ^ k * (scalar w⁻¹ * y))
  rw [← mul_assoc (R ^ k), he, mul_assoc (scalar w⁻¹)]
  simp only [y, inv_pow, map_mul, map_inv]
  group

end Langlands.KazhdanPatterson
