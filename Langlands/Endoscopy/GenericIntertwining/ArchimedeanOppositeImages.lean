import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactGrades
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs

/-! # The compact diagonal determined by two opposite root images -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.GroupScheme.SplitExistence

variable {F K G : Type*} [RCLike F] [RCLike K] [Group G]

/-- Comparison of two rank-one charts in an ambient group by their upper and lower root images. -/
structure OppositeImages (φ : SL2.G F →* G) (ψ : SL2.G K →* G) where
  upper : F ≃ₗ[ℝ] K
  upper_eq : ∀ x, φ (sl2Upper x) = ψ (sl2Upper (upper x))
  lower : ∀ x, ∃ y, φ (sl2Lower x) = ψ (sl2Lower y)
  injective : Function.Injective fun x => ψ (sl2Upper x)

namespace OppositeImages

variable {φ : SL2.G F →* G} {ψ : SL2.G K →* G}

private theorem lower_add (x y : K) : sl2Lower (x+y) = sl2Lower x * sl2Lower y := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [sl2Lower, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem disjoint (hi : Function.Injective fun x => ψ (sl2Upper x))
    {x y : K} (h : ψ (sl2Upper x) = ψ (sl2Lower y)) : x = 0 := by
  let a : Kˣ := Units.mk0 2 (by norm_num)
  have hl : sl2Diag a * sl2Lower (4*y) = sl2Lower y * sl2Diag a := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [sl2Lower, sl2Diag, Matrix.mul_apply, Fin.sum_univ_two, a, Units.val_inv_eq_inv_val]
    ring
  have hh : ψ (sl2Upper (4*x)) = ψ (sl2Lower (4*y)) := by
    have he (z : K) : 4*z = (z+z)+(z+z) := by ring
    simp only [he, SL2.sl2Upper_add, lower_add, map_mul, h]
  have hm : (a : K)^2 * (4*x) = x := by
    apply hi
    apply mul_right_cancel (b := ψ (sl2Diag a))
    change ψ (sl2Upper _) * _ = ψ (sl2Upper _) * _
    rw [← map_mul, ← SL2.root_action, map_mul, hh, ← map_mul, hl, map_mul, h]
  change (2 : K)^2 * (4*x) = x at hm
  have hz : (15 : K) * x = 0 := by linear_combination hm
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

private theorem triangular (g : SL2.G K) (hg : g.val 1 0 = 0) (x : K) :
    g * sl2Upper x = sl2Upper (g.val 0 0 ^ 2 * x) * g := by
  have hd := g.property
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hd
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sl2Upper, hg]
  linear_combination -(g.val 0 0 * x) * hd

/-- An element conjugating a nonzero upper element to a lower element in the image
has vanishing upper left entry already in the chart. -/
private theorem exchanges (hi : Function.Injective fun x => ψ (sl2Upper x))
    (g : SL2.G K) {x y : K} (hx : x ≠ 0)
    (h : ψ g * ψ (sl2Upper x) = ψ (sl2Lower y) * ψ g) : g.val 0 0 = 0 := by
  by_contra hn
  let c := -(g.val 1 0) / g.val 0 0
  let z := sl2Lower c * g
  have h₀ : z.val 1 0 = 0 := by
    unfold z
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    simp [Fin.sum_univ_two, sl2Lower, c, hn]
  have h₁ : z.val 0 0 = g.val 0 0 := by
    unfold z
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    simp [Fin.sum_univ_two, sl2Lower]
  have he : ψ (sl2Upper (z.val 0 0 ^ 2 * x)) = ψ (sl2Lower y) := by
    apply mul_right_cancel (b := ψ z)
    rw [← map_mul, ← triangular z h₀]
    unfold z
    rw [map_mul, map_mul, mul_assoc, h, ← mul_assoc, ← map_mul, ← lower_add, add_comm c y,
      lower_add, map_mul, mul_assoc]
  exact mul_ne_zero (pow_ne_zero _ (h₁.trans_ne hn)) hx (disjoint hi he)

private theorem braid (a : Fˣ) :
    sl2Upper (a : F) * sl2Lower (-((a⁻¹ : Fˣ) : F)) * sl2Upper (a : F) =
      sl2Diag a * sl2Weyl := by
  simpa using sl2Upper_mul_sl2Lower_mul_sl2Upper (-a⁻¹)

variable (p : OppositeImages φ ψ)

def unit (a : Fˣ) : Kˣ := Units.mk0 (p.upper a) (p.upper.map_ne_zero_iff.mpr a.ne_zero)

theorem weyl (a : Fˣ) : φ (sl2Diag a * sl2Weyl) = ψ (sl2Diag (p.unit a) * sl2Weyl) := by
  obtain ⟨y,hy⟩ := p.lower (-((a⁻¹ : Fˣ) : F))
  let x : K := p.upper a
  have hx : x ≠ 0 := (p.unit a).ne_zero
  have he : ψ (sl2Upper x * sl2Lower y * sl2Upper x) = φ (sl2Diag a * sl2Weyl) := by
    simp only [← braid, map_mul, p.upper_eq, hy, x]
  have hr : (sl2Upper x * sl2Lower y * sl2Upper x).val 0 0 = 0 := by
    refine exchanges p.injective _ (y := y) hx ?_
    rw [he, ← hy, show ψ (sl2Upper x) = φ (sl2Upper (a : F)) from (p.upper_eq _).symm,
      ← map_mul, ← map_mul]
    congr 1
    conv_lhs => rw [← sl2Lower_mul_sl2Upper_mul_sl2Lower]
    conv_rhs => rw [← braid]
    simp only [mul_assoc]
  have hh : 1 + x*y = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hr
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sl2Upper, sl2Lower] using hr
  have hy' : y = -((p.unit a)⁻¹ : Kˣ).val := by
    rw [Units.val_inv_eq_inv_val]
    change y = -x⁻¹
    apply mul_left_cancel₀ hx
    rw [mul_neg, mul_inv_cancel₀ hx]
    linear_combination hh
  rw [← he, hy', ← braid]
  rfl

private theorem diag_mul (a b : Fˣ) : sl2Diag a * sl2Diag b = sl2Diag (a*b) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diag, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

include p in
theorem diagonal (a : Fˣ) : φ (sl2Diag a) = ψ (sl2Diag (p.unit a / p.unit 1)) := by
  apply mul_right_cancel (b := φ (sl2Diag 1 * sl2Weyl))
  conv_rhs => rw [p.weyl]
  rw [← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, diag_mul, diag_mul,
    mul_one, div_mul_cancel, p.weyl]

include p in
theorem neg_one : φ (sl2Diag (-1 : Fˣ)) = ψ (sl2Diag (-1 : Kˣ)) := by
  have h : p.unit (-1) / p.unit 1 = -1 := by
    rw [div_eq_iff_eq_mul, neg_one_mul]
    apply Units.ext
    change p.upper ((-1 : Fˣ) : F) = -p.upper ((1 : Fˣ) : F)
    simp
  rw [p.diagonal, h]

theorem square (a : Fˣ) :
    ((↑(p.unit a / p.unit 1) : K) ^ 2) * p.upper 1 = p.upper ((a : F)^2) := by
  apply p.injective
  apply mul_right_cancel (b := ψ (sl2Diag (p.unit a / p.unit 1)))
  change ψ (sl2Upper _) * _ = ψ (sl2Upper _) * _
  rw [← map_mul, ← SL2.root_action, map_mul, ← p.diagonal, ← p.upper_eq, ← p.upper_eq,
    ← map_mul, SL2.root_action, mul_one, map_mul]

include p in
theorem same_dimension : Module.finrank ℝ F = Module.finrank ℝ K :=
  p.upper.finrank_eq

section Complex

open Complex
open scoped ComplexConjugate

variable {φ₁ ψ₁ : SL2.G ℂ →* G} (q : OppositeImages φ₁ ψ₁)

private theorem orientation :
    q.upper I = I * q.upper 1 ∨ q.upper I = -I * q.upper 1 := by
  let a := Units.mk0 I I_ne_zero
  have h₁ : q.upper 1 ≠ 0 := q.upper.map_ne_zero_iff.mpr one_ne_zero
  have h : (↑(q.unit a / q.unit 1) : ℂ)^2 = I^2 := by
    apply mul_right_cancel₀ h₁
    rw [q.square]
    change q.upper (I^2) = I^2 * q.upper 1
    rw [I_sq, map_neg, neg_one_mul]
  rw [Units.val_div_eq_div_val] at h
  change (q.upper I / q.upper 1)^2 = I^2 at h
  simpa only [div_eq_iff h₁] using sq_eq_sq_iff_eq_or_eq_neg.mp h

private theorem expand (z : ℂ) :
    q.upper z = z.re * q.upper 1 + z.im * q.upper I := by
  have h : z = z.re • (1 : ℂ) + z.im • I := by
    rw [real_smul, real_smul, mul_one, re_add_im]
  calc
    q.upper z = q.upper (z.re • (1 : ℂ) + z.im • I) := congrArg q.upper h
    _ = _ := by rw [map_add, map_smul, map_smul, real_smul, real_smul]

include q in
/-- A single choice of orientation works for every point of the circle. -/
theorem circle :
    (∀ a : ℂˣ, φ₁ (sl2Diag a) = ψ₁ (sl2Diag a)) ∨
    (∀ a : ℂˣ, ‖(a : ℂ)‖ = 1 → φ₁ (sl2Diag a) = ψ₁ (sl2Diag a⁻¹)) := by
  have h (a b : ℂˣ) (he : q.upper a = (b : ℂ) * q.upper 1) :
      φ₁ (sl2Diag a) = ψ₁ (sl2Diag b) := by
    have hu : q.unit a / q.unit 1 = b := by
      rw [div_eq_iff_eq_mul]
      exact Units.ext he
    rw [q.diagonal, hu]
  rcases q.orientation with hi | hi
  · left
    intro a
    apply h
    rw [q.expand, hi, ← mul_assoc, ← add_mul, re_add_im]
  · right
    intro a ha
    apply h
    rw [q.expand, hi, Units.val_inv_eq_inv_val, inv_eq_conj ha, ← mul_assoc, ← add_mul]
    congr 1
    simpa only [map_add, map_mul, conj_ofReal, conj_I] using congrArg conj (re_add_im (a : ℂ))

end Complex

section Ranges

variable [TopologicalSpace G]

/-- Recover the linear change of upper parameter from the images of the two charts. -/
theorem of_ranges
    (hφ : Topology.IsEmbedding fun x => φ (sl2Upper x))
    (hψ : Topology.IsEmbedding fun x => ψ (sl2Upper x))
    (hu : Set.range (fun x => φ (sl2Upper x)) = Set.range (fun y => ψ (sl2Upper y)))
    (hl : Set.range (fun x => φ (sl2Lower x)) ⊆ Set.range (fun y => ψ (sl2Lower y))) :
    Nonempty (OppositeImages φ ψ) := by
  have hex (x : F) : ∃ y, ψ (sl2Upper y) = φ (sl2Upper x) := by
    change φ (sl2Upper x) ∈ Set.range (fun y => ψ (sl2Upper y))
    rw [← hu]
    exact Set.mem_range_self x
  choose f hf using hex
  have ha (x y : F) : f (x+y) = f x + f y := by
    apply hψ.injective
    change ψ (sl2Upper _) = ψ (sl2Upper _)
    rw [hf, SL2.sl2Upper_add, SL2.sl2Upper_add, map_mul, map_mul, hf, hf]
  let g : F →+ K := AddMonoidHom.mk' f ha
  have hc : Continuous g := by
    rw [hψ.isInducing.continuous_iff]
    exact (show (fun y => ψ (sl2Upper y)) ∘ g = fun x => φ (sl2Upper x) from
      funext hf).symm ▸ hφ.continuous
  have hb : Function.Bijective g := by
    constructor
    · intro x y hxy
      apply hφ.injective
      change φ (sl2Upper _) = φ (sl2Upper _)
      rw [← hf, ← hf, show f x = f y from hxy]
    · intro y
      have hy : ψ (sl2Upper y) ∈ Set.range (fun x => φ (sl2Upper x)) := by
        rw [hu]
        exact Set.mem_range_self y
      obtain ⟨x,hx⟩ := hy
      exact ⟨x, hψ.injective ((hf x).trans hx)⟩
  refine ⟨⟨LinearEquiv.ofBijective (g.toRealLinearMap hc).toLinearMap hb,
    fun x => (hf x).symm, ?_, hψ.injective⟩⟩
  intro x
  obtain ⟨y,hy⟩ := hl (Set.mem_range_self x)
  exact ⟨y,hy.symm⟩

end Ranges

end OppositeImages
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
