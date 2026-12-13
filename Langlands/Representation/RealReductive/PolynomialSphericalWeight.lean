import Langlands.Representation.RealReductive.CartanShellDecay
import Langlands.Representation.RealReductive.SphericalXiLocalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Spherical bounds with polynomial losses -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Langlands.LinearLieGroup
open scoped Pointwise Topology
namespace Langlands.RealReductive
open RealReductiveGroup XiLocalization

universe u v
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (d : R.IwasawaCoordinates) (r : ℝ)

/-- The spherical majorant with a polynomial loss of order `r`. -/
def polynomialXi (g : G) : ℝ := sphericalXi d g * (1 + R.cartanLength g) ^ r

theorem polynomialXi_pos (g : G) : 0 < polynomialXi d r g :=
  mul_pos (sphericalXi_pos d g) (Real.rpow_pos_of_pos (base_pos (R := R) g) _)

open private exists_cartanLength_succ_translate_le from
  Langlands.Representation.RealReductive.SphericalXiWeightTranslation

theorem polynomialXi_translate (hI : R.IsInnerType) (hr : 0 ≤ r) :
    HasCompactTranslateBounds (polynomialXi d r) := by
  intro S T hS hT
  have hw : HasCompactTranslateBounds (sphericalXi d) := by
    intro U V hU hV
    simpa using hasCompactTranslateBounds_sphericalWeight hI d (r := 0) le_rfl hU hV
  obtain ⟨C,hC,h⟩ := hw hS hT
  obtain ⟨D,hD,hL⟩ := exists_cartanLength_succ_translate_le (R := R)
    (hS.union hS.inv) (hT.union hT.inv)
  have hd := zero_le_one.trans hD
  have aux (x y : G) (hx : sphericalXi d x ≤ C * sphericalXi d y)
      (hy : 1 + R.cartanLength x ≤ D * (1 + R.cartanLength y)) :
      polynomialXi d r x ≤ C * D ^ r * polynomialXi d r y := by
    have hb := Real.rpow_le_rpow (base_pos (R := R) _).le hy hr
    rw [Real.mul_rpow hd (base_pos (R := R) _).le] at hb
    unfold polynomialXi
    rw [mul_mul_mul_comm C]
    exact mul_le_mul hx hb (Real.rpow_nonneg (base_pos (R := R) _).le _)
      (mul_nonneg (zero_le_one.trans hC) (sphericalXi_pos d _).le)
  refine ⟨C * D ^ r, one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hD hr), ?_⟩
  intro a b ha hb g
  refine ⟨aux _ _ (h ha hb g).1 (hL (Or.inl ha) (Or.inl hb) g), aux _ _ (h ha hb g).2 ?_⟩
  simpa only [← mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right, inv_mul_cancel, one_mul] using
    hL (Or.inr (inv_mem_inv.mpr ha)) (Or.inr (inv_mem_inv.mpr hb)) (a * g * b)

open private RealReductiveGroup.IwasawaCoordinates.exists_compact_shellSteps from
  Langlands.Representation.RealReductive.CartanShellDecay
open private memLp_of_exponential_bounds from
  Langlands.Representation.RealReductive.SphericalXiShellBounds
private theorem cartanLength_exp_smul_of_nonneg (Z : R.pSpace) {t : ℝ} (ht : 0 ≤ t) :
    R.cartanLength (R.exp (t • (Z : R.lieAlgebra))) =
      t * R.cartanLength (R.exp (Z : R.lieAlgebra)) := by
  change R.cartanLength (R.exp ((t • Z : R.pSpace) : R.lieAlgebra)) = _
  rw [R.cartanLength_exp_eq_sqrt_traceForm, R.cartanLength_exp_eq_sqrt_traceForm]
  simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show t * (t * involutionTraceForm R.dagger (Z : R.lieAlgebra) (Z : R.lieAlgebra)) / 2 =
    (t * t) * (involutionTraceForm R.dagger (Z : R.lieAlgebra) (Z : R.lieAlgebra) / 2) by ring,
    Real.sqrt_mul (mul_nonneg ht ht), Real.sqrt_mul_self ht]

private theorem shell_length {n : ℕ} (α : Fin n → Module.Dual ℝ d.split)
    (hcompact : IsCompact (d.cartanShell α 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, ∀ g ∈ d.cartanShell α j,
      1 + R.cartanLength (g : G) ≤ B * (j + 1 : ℝ) := by
  obtain ⟨S,hS,hSstep⟩ := RealReductiveGroup.IwasawaCoordinates.exists_compact_shellSteps d α hcompact
  have hc : Continuous (fun Y : d.split => R.cartanLength (R.exp (Y : R.lieAlgebra))) :=
    R.continuous_cartanLength_of_traceForm.comp (R.continuous_exp.comp continuous_subtype_val)
  obtain ⟨B,hB⟩ := (hS.image hc).bddAbove
  refine ⟨1 + max 0 B, by positivity, fun j g hg => ?_⟩
  obtain ⟨H, hH, hch, hj, hj1, k₁, k₂, hg⟩ := hg
  let N := (j : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let Y : d.split := N⁻¹ • H
  have hY : (Y : R.lieAlgebra) ∈ R.lieZeroGroup :=
    R.lieZeroGroup.smul_mem N⁻¹ hH
  have hYc (i : Fin n) : 0 ≤ α i Y := by
    change 0 ≤ α i (N⁻¹ • H)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hN.le) (hch i)
  have hYρ : d.rho Y = d.rho H / N := by
    change d.rho (N⁻¹ • H) = d.rho H / N
    rw [map_smul, smul_eq_mul, div_eq_inv_mul]
  have hYS : Y ∈ S := hSstep Y hY hYc
    (hYρ ▸ div_nonneg ((Nat.cast_nonneg j).trans hj) hN.le)
    (hYρ ▸ (div_le_one hN).mpr hj1)
  have hscale : N • Y = H := by
    change N • (N⁻¹ • H) = H
    rw [smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
  have he : R.cartanLength (g : G) = N * R.cartanLength (R.exp (Y : R.lieAlgebra)) := by
    let k₁' : R.maximalCompact := ⟨((k₁ : R.zeroGroup) : G), k₁.property⟩
    let k₂' : R.maximalCompact := ⟨((k₂ : R.zeroGroup) : G), k₂.property⟩
    rw [hg]
    change R.cartanLength ((k₁' : G) * R.exp (H : R.lieAlgebra) * (k₂' : G)) = _
    rw [R.cartanLength_mul_exp_mul k₁' k₂' ⟨H,d.isMaximalAbelian.prop.1 H.property⟩]
    change R.cartanLength (R.exp (H : R.lieAlgebra)) = _
    rw [← hscale]
    exact cartanLength_exp_smul_of_nonneg (R := R) ⟨Y,d.isMaximalAbelian.prop.1 Y.property⟩ hN.le
  rw [he, add_mul 1 (max 0 B), one_mul, mul_comm (max 0 B)]
  exact add_le_add (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left ((hB (mem_image_of_mem _ hYS)).trans (le_max_right ..)) hN.le)

private theorem poly_exp_bound {b c : ℝ} (hbc : b < c) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j : ℕ, Real.exp (-c * j) * ((j : ℝ) + 1) ^ r ≤ L * Real.exp (-b * j) := by
  have ht : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r (c-b)
    (sub_pos.mpr hbc)).comp ht).bddAbove_range
  refine ⟨max 0 M * Real.exp (c-b), by positivity, fun j => ?_⟩
  have h : ((j : ℝ) + 1) ^ r * Real.exp (-(c-b) * (j+1 : ℝ)) ≤ max 0 M :=
    (hM (mem_range_self j)).trans (le_max_right ..)
  rw [mul_assoc, ← Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [mul_assoc, ← Real.exp_add, mul_comm]
  exact le_of_eq (by ring_nf)

/-- Every fixed polynomial loss is harmless for exponents strictly above two. -/
theorem polynomialXi_memLp (hR : R.IsInnerType) [MeasurableSpace R.zeroGroup]
    [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (hr : 0 ≤ r)
    (p : ℝ) (hp : 2 < p) :
    MemLp (fun g : R.zeroGroup => polynomialXi d r (g : G)) (ENNReal.ofReal p) μ := by
  let : T2Space G := R.t2Space
  obtain ⟨n, e, α, hpos, hroot, hρ⟩ := d.positiveRootBasis
  obtain ⟨hcompact, hcover, hvol⟩ := d.cartanShellVolume hR e α hpos hroot hρ μ
  obtain ⟨B,hB,hσ⟩ := shell_length d α (hcompact 0)
  let q := (p + 2) / 2
  let a := (q + 2) / 2
  let b := q / p
  have hq : 2 < q := by dsimp [q]; linarith
  have hp0 : 0 < p := by linarith
  have hb : 0 < b := div_pos (by linarith) hp0
  have hbp : b * p = q := div_mul_cancel₀ _ hp0.ne'
  have ha : 2 < a := by dsimp [a]; linarith
  have hgap : a < b * p := by rw [hbp]; dsimp [a]; linarith
  have hb1 : b < 1 := (div_lt_one hp0).mpr (by dsimp [q]; linarith)
  obtain ⟨C, hC, hCbound⟩ := hvol a ha
  obtain ⟨c,hbc,hc⟩ := exists_between hb1
  obtain ⟨D,hD,hd⟩ := d.cartanShellDecay hR e α hpos hroot (hcompact 0) c (hb.trans hbc) hc
  obtain ⟨L,hL,hpoly⟩ := poly_exp_bound r hbc
  have hcont : Continuous (fun g : R.zeroGroup => polynomialXi d r (g : G)) := by
    simpa only [weight, neg_neg, polynomialXi, Function.comp_def] using
      (weight_cont d (-r)).comp (continuous_subtype_val (p := fun g => g ∈ R.zeroGroup))
  refine memLp_of_exponential_bounds hcont.aestronglyMeasurable hp0 hgap hC
    (show 0 ≤ D * B ^ r * L by positivity) _ (fun j => (hcompact j).measurableSet) hcover hCbound ?_
  intro j g hg
  rw [Real.norm_of_nonneg (polynomialXi_pos d r _).le, polynomialXi]
  have hs := Real.rpow_le_rpow (base_pos (R := R) _).le (hσ j g hg) hr
  rw [Real.mul_rpow hB (by positivity)] at hs
  refine (mul_le_mul (hd j g hg) hs (Real.rpow_nonneg (base_pos (R := R) _).le _)
    (by positivity)).trans ?_
  rw [mul_mul_mul_comm D, mul_assoc (D * B ^ r)]
  exact mul_le_mul_of_nonneg_left (hpoly j) (by positivity)

end Langlands.RealReductive
