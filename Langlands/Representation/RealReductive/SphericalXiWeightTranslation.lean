import Langlands.Representation.RealReductive.CartanLengthProduct
import Langlands.Representation.RealReductive.SphericalXiLogComparison

/-! # Spherical weights under two-sided compact translations -/

set_option autoImplicit false

open Langlands.LinearLieGroup Set
open scoped Pointwise

namespace Langlands.RealReductive

/-- On each pair of compact sets of translating elements, the weight at `a * g * b`
and the weight at `g` bound one another by a fixed factor. -/
def HasCompactTranslateBounds {G : Type*} [Mul G] [TopologicalSpace G] (W : G → ℝ) : Prop :=
  ∀ {S T : Set G}, IsCompact S → IsCompact T →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b : G}, a ∈ S → b ∈ T → ∀ g : G,
      W (a * g * b) ≤ C * W g ∧ W g ≤ C * W (a * g * b)

theorem HasCompactTranslateBounds.comp {G H : Type*} [Monoid G] [Monoid H]
    [TopologicalSpace G] [TopologicalSpace H] {W : G → ℝ}
    (hW : HasCompactTranslateBounds W) (f : H →* G) (hf : Continuous f) :
    HasCompactTranslateBounds (W ∘ f) := by
  intro S T hS hT
  obtain ⟨C, hC, hBound⟩ := hW (hS.image hf) (hT.image hf)
  refine ⟨C, hC, fun ha hb g => ?_⟩
  simpa only [Function.comp_apply, map_mul] using
    hBound (mem_image_of_mem f ha) (mem_image_of_mem f hb) (f g)

namespace RealReductiveGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

private theorem cartanLength_succ_pos (g : G) : 0 < 1 + R.cartanLength g :=
  add_pos_of_pos_of_nonneg zero_lt_one (R.cartanLength_nonneg g)

private theorem exists_cartanLength_succ_translate_le {S T : Set G}
    (hS : IsCompact S) (hT : IsCompact T) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {a b : G}, a ∈ S → b ∈ T → ∀ g : G,
      1 + R.cartanLength (a * g * b) ≤ D * (1 + R.cartanLength g) := by
  obtain ⟨L, hL, hMul⟩ := R.exists_cartanLength_mul_le
  let M := max 1 L
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hPlus (x y : G) : 1 + R.cartanLength (x * y) ≤
      M * ((1 + R.cartanLength x) * (1 + R.cartanLength y)) := by
    have hx := R.cartanLength_nonneg x
    have hy := R.cartanLength_nonneg y
    calc
      _ ≤ 1 + L * (R.cartanLength x + R.cartanLength y) := add_le_add_right (hMul x y) _
      _ ≤ M + M * (R.cartanLength x + R.cartanLength y) :=
        add_le_add hM (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hx hy))
      _ = M * (1 + (R.cartanLength x + R.cartanLength y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hx hy]) hM0
  obtain ⟨C, hC⟩ := ((hS.union hT).image R.continuous_cartanLength_of_traceForm).bddAbove
  let B := max 0 C
  have hB (x : G) (hx : x ∈ S ∪ T) : 1 + R.cartanLength x ≤ 1 + B :=
    add_le_add_right ((hC (mem_image_of_mem _ hx)).trans (le_max_right _ _)) _
  let D := (M * (1 + B)) ^ 2
  have hD : 1 ≤ D := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hM
    (le_add_of_nonneg_right (le_max_left 0 C)))
  refine ⟨D, hD, fun {a b} ha hb g => ?_⟩
  calc
    _ ≤ M * ((1 + R.cartanLength (a * g)) * (1 + R.cartanLength b)) := hPlus (a * g) b
    _ ≤ M * ((M * ((1 + R.cartanLength a) * (1 + R.cartanLength g))) *
        (1 + R.cartanLength b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hPlus a g)
        (cartanLength_succ_pos (R := R) b).le) hM0
    _ ≤ M * ((M * ((1 + B) * (1 + R.cartanLength g))) * (1 + B)) := by
      apply mul_le_mul_of_nonneg_left _ hM0
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (hB a (Or.inl ha)) (cartanLength_succ_pos (R := R) g).le) hM0) (hB b (Or.inr hb))
        (cartanLength_succ_pos (R := R) b).le (mul_nonneg hM0
          (mul_nonneg (add_nonneg zero_le_one (le_max_left 0 C))
            (cartanLength_succ_pos (R := R) g).le))
    _ = _ := by dsimp only [D]; ring

private theorem exists_iwasawaLogModulus_bound (d : R.IwasawaCoordinates) {S : Set G}
    (hS : IsCompact S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ S, d.iwasawaLogModulus g ≤ C := by
  let f (p : R.maximalCompact × G) := |d.rho (d.projection ((p.1 : G) * p.2))|
  have hf : Continuous f := (d.rho.continuous_of_finiteDimensional.comp
    (d.continuous_projection.comp ((continuous_subtype_val.comp continuous_fst).mul
      continuous_snd))).abs
  obtain ⟨C, hC⟩ := (isCompact_univ.prod hS).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun g hg => ciSup_le fun k => ?_⟩
  have h := hC (k, g) ⟨mem_univ _, hg⟩
  change |d.rho (d.projection ((k : G) * g))| ≤ max 0 C
  exact (by simpa only [f, Real.norm_eq_abs, abs_abs] using h : _ ≤ C).trans (le_max_right _ _)

/-- For a group of inner type, `Ξ (1 + σ)^{-r}` has uniform comparison in both
directions under multiplication on either side by elements of compact sets. -/
theorem hasCompactTranslateBounds_sphericalWeight (hI : R.IsInnerType) (d : R.IwasawaCoordinates)
    {r : ℝ} (hr : 0 ≤ r) :
    HasCompactTranslateBounds (fun g : G => sphericalXi d g * (1 + R.cartanLength g) ^ (-r)) := by
  intro S T hS hT
  let U := S ∪ S⁻¹
  let V := T ∪ T⁻¹
  have hU : IsCompact U := hS.union hS.inv
  have hV : IsCompact V := hT.union hT.inv
  have hUinv {a : G} (ha : a ∈ U) : a⁻¹ ∈ U :=
    ha.elim (fun hs => Or.inr (inv_mem_inv.mpr hs)) (fun hs => Or.inl (mem_inv.mp hs))
  have hVinv {b : G} (hb : b ∈ V) : b⁻¹ ∈ V :=
    hb.elim (fun ht => Or.inr (inv_mem_inv.mpr ht)) (fun ht => Or.inl (mem_inv.mp ht))
  obtain ⟨D, hD, hLength⟩ := exists_cartanLength_succ_translate_le (R := R) hU hV
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨A₀, hA₀, hA⟩ := exists_iwasawaLogModulus_bound d hU
  obtain ⟨B₀, hB₀, hB⟩ := exists_iwasawaLogModulus_bound d hV
  let W (g : G) := sphericalXi d g * (1 + R.cartanLength g) ^ (-r)
  let C := Real.exp (A₀ + B₀) * D ^ r
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (add_nonneg hA₀ hB₀)) (Real.one_le_rpow hD hr)
  have hCancel (a b g : G) : a⁻¹ * (a * g * b) * b⁻¹ = g := by group
  have hUpper {a b : G} (ha : a ∈ U) (hb : b ∈ V) (g : G) :
      W (a * g * b) ≤ C * W g := by
    have hRight := (abs_le.mp (d.abs_log_sphericalXi_mul_sub_le (a * g) b)).2.trans (hB b hb)
    have hLeft := (abs_le.mp (d.abs_log_sphericalXi_mul_left_sub_le hI a g)).2.trans
      (hA a⁻¹ (hUinv ha))
    have hLog : Real.log (sphericalXi d (a * g * b)) ≤ A₀ + B₀ + Real.log (sphericalXi d g) := by
      linarith
    have hXi : sphericalXi d (a * g * b) ≤ Real.exp (A₀ + B₀) * sphericalXi d g := by
      have h := Real.exp_le_exp.mpr hLog
      rwa [Real.exp_log (sphericalXi_pos d _), Real.exp_add, Real.exp_log (sphericalXi_pos d _)] at h
    have hBack := hLength (hUinv ha) (hVinv hb) (a * g * b)
    rw [hCancel] at hBack
    have hx := cartanLength_succ_pos (R := R) g
    have hxy : (1 + R.cartanLength g) / D ≤ 1 + R.cartanLength (a * g * b) :=
      (div_le_iff₀ hDpos).2 (by simpa only [mul_comm] using hBack)
    have hPow : (1 + R.cartanLength (a * g * b)) ^ (-r) ≤
        D ^ r * (1 + R.cartanLength g) ^ (-r) := by
      calc
        _ ≤ ((1 + R.cartanLength g) / D) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hx hDpos) hxy (neg_nonpos.mpr hr)
        _ = _ := by rw [Real.div_rpow hx.le hDpos.le, Real.rpow_neg hDpos.le, div_inv_eq_mul, mul_comm]
    calc
      W (a * g * b) ≤ (Real.exp (A₀ + B₀) * sphericalXi d g) *
          (D ^ r * (1 + R.cartanLength g) ^ (-r)) :=
        mul_le_mul hXi hPow
          (Real.rpow_nonneg (cartanLength_succ_pos (R := R) _).le _)
          (mul_nonneg (Real.exp_nonneg _) (sphericalXi_pos d _).le)
      _ = C * W g := by dsimp only [C, W]; ring
  refine ⟨C, hC, fun {a b} ha hb g => ⟨hUpper (Or.inl ha) (Or.inl hb) g, ?_⟩⟩
  have h := hUpper (hUinv (show a ∈ U from Or.inl ha)) (hVinv (show b ∈ V from Or.inl hb)) (a * g * b)
  rwa [hCancel] at h

end RealReductiveGroup

end Langlands.RealReductive
