import Langlands.Representation.RealReductive.CartanRadialSpeed
import Langlands.Representation.RealReductive.IwasawaHeightFlow
import Langlands.Representation.RealReductive.ProductExpChart

/-! # Compactness and compact translation invariance of Cartan tubes -/

noncomputable section

open Set Metric
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

open Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)

/-- The Cartan radius whose sublevels at `r ≥ 0` are `R.cartanTube B r`. -/
def cartanRadius (g : G) : ℝ := Real.sqrt (B.cartanRadiusSq g)

theorem continuous_cartanRadius : Continuous B.cartanRadius := by
  let := R.expChartedSpace
  let := R.compactChartedSpace
  obtain ⟨d, hd⟩ := (cartanDecomposition A G R).1
  have hfactor : R.cartanPFactor = fun g => (d.symm g).2 := by
    funext g
    obtain ⟨q, hq⟩ := d.surjective g
    change d q = g at hq
    subst g
    rw [d.symm_apply_apply, hd, R.cartanPFactor_cartanMap]
  have hX : Continuous (fun g : G => (R.cartanPFactor g : R.lieAlgebra)) := by
    rw [hfactor]
    exact continuous_subtype_val.comp (continuous_snd.comp d.symm.continuous)
  exact Real.continuous_sqrt.comp
    (B.form.toContinuousBilinearMap.continuous₂.comp (hX.prodMk hX))

theorem cartanRadius_nonneg (g : G) : 0 ≤ B.cartanRadius g := Real.sqrt_nonneg _

theorem cartanRadius_pow_two (g : G) : B.cartanRadius g ^ 2 = B.cartanRadiusSq g :=
  Real.sq_sqrt (B.cartanRadiusSq_nonneg g)

theorem mem_cartanTube_iff_cartanRadius_le (g : G) {r : ℝ} (hr : 0 ≤ r) :
    g ∈ R.cartanTube B r ↔ B.cartanRadius g ≤ r := by
  rw [B.mem_cartanTube_iff, cartanRadius, Real.sqrt_le_iff]
  simp only [hr, true_and]

theorem cartanRadius_le_smoothedCartanRadius (ε : ℝ) (g : G) :
    B.cartanRadius g ≤ B.smoothedCartanRadius ε g :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ε))

theorem smoothedCartanRadius_le_cartanRadius_add {ε : ℝ} (hε : 0 ≤ ε) (g : G) :
    B.smoothedCartanRadius ε g ≤ B.cartanRadius g + ε := by
  rw [smoothedCartanRadius, Real.sqrt_le_iff, ← B.cartanRadius_pow_two g]
  refine ⟨add_nonneg (B.cartanRadius_nonneg g) hε, ?_⟩
  nlinarith [mul_nonneg (B.cartanRadius_nonneg g) hε]

private theorem isCompact_pSpace_form_sublevel (r : ℝ) :
    IsCompact {X : R.pSpace | B.form X X ≤ r ^ 2} := by
  let q (X : R.pSpace) := B.form X X
  have hq : Continuous q :=
    B.form.toContinuousBilinearMap.continuous₂.comp (continuous_subtype_val.prodMk continuous_subtype_val)
  have hpos (X : R.pSpace) (hX : X ≠ 0) : 0 < q X :=
    B.pos_of_mem_pSpace X X.property fun hz => hX (Subtype.ext hz)
  have hunitPos (X : R.pSpace) (hX : X ∈ sphere (0 : R.pSpace) 1) : 0 < q X := by
    apply hpos
    intro hz
    have hn := mem_sphere_zero_iff_norm.mp hX
    simp [hz] at hn
  obtain ⟨c, hc, hbound⟩ :=
    (isCompact_sphere (0 : R.pSpace) 1).exists_forall_le' hq.continuousOn hunitPos
  refine (isCompact_closedBall (0 : R.pSpace) (Real.sqrt (r ^ 2 / c))).of_isClosed_subset
    (isClosed_le hq continuous_const) ?_
  intro X hX
  rw [mem_closedBall_zero_iff]
  by_cases hzero : X = 0
  · simp [hzero, Real.sqrt_nonneg]
  let U : R.pSpace := ‖X‖⁻¹ • X
  have hnorm : ‖X‖ ≠ 0 := norm_ne_zero_iff.mpr hzero
  have hU : U ∈ sphere (0 : R.pSpace) 1 := by
    change ‖X‖⁻¹ • X ∈ sphere (0 : R.pSpace) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg X)),
      inv_mul_cancel₀ hnorm]
  have hscale : ‖X‖ • U = X := by
    change ‖X‖ • (‖X‖⁻¹ • X) = X
    rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  have hqscale : q X = ‖X‖ ^ 2 * q U := by
    calc
      q X = q (‖X‖ • U) := congrArg q hscale.symm
      _ = _ := by
        simp only [q, SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, pow_two, mul_assoc]
  have hle : ‖X‖ ^ 2 * c ≤ r ^ 2 := by
    calc
      _ ≤ ‖X‖ ^ 2 * q U := mul_le_mul_of_nonneg_left (hbound U hU) (sq_nonneg _)
      _ = q X := hqscale.symm
      _ ≤ _ := hX
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).2 hle)

/-- Each closed Cartan tube is compact for the group topology. -/
theorem isCompact_cartanTube (r : ℝ) : IsCompact (R.cartanTube B r) := by
  let := R.expChartedSpace
  let := R.compactChartedSpace
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨d, hd⟩ := (cartanDecomposition A G R).1
  let C := {X : R.pSpace | B.form X X ≤ r ^ 2}
  have hC : IsCompact ((univ : Set R.maximalCompact) ×ˢ C) :=
    isCompact_univ.prod (B.isCompact_pSpace_form_sublevel r)
  have he : R.cartanTube B r = R.cartanMap '' ((univ : Set R.maximalCompact) ×ˢ C) := by
    ext g
    constructor
    · rintro ⟨k, hk, X, hX, hle, rfl⟩
      exact ⟨(⟨k, hk⟩, ⟨X, hX⟩), ⟨mem_univ _, hle⟩, rfl⟩
    · rintro ⟨⟨k, X⟩, ⟨_, hX⟩, rfl⟩
      exact ⟨k, k.property, X, X.property, hX, rfl⟩
  rw [he, ← hd]
  exact hC.image d.continuous

theorem exists_cartanTube_contains_isCompact {C : Set G} (hC : IsCompact C) :
    ∃ r ≥ 0, C ⊆ R.cartanTube B r := by
  obtain ⟨r, hr⟩ := hC.bddAbove_image B.continuous_cartanRadius.continuousOn
  refine ⟨max r 0, le_max_right _ _, fun g hg => ?_⟩
  exact (B.mem_cartanTube_iff_cartanRadius_le g (le_max_right _ _)).2
    ((hr (mem_image_of_mem _ hg)).trans (le_max_left _ _))

private theorem cartanRadiusSq_cartanMap (k : R.maximalCompact) (X : R.pSpace) :
    B.cartanRadiusSq (R.cartanMap (k, X)) = B.form X X := by
  rw [cartanRadiusSq, R.cartanPFactor_cartanMap]

@[simp] theorem cartanRadiusSq_compact_mul (g : G) (k : R.maximalCompact) :
    B.cartanRadiusSq ((k : G) * g) = B.cartanRadiusSq g := by
  obtain ⟨d, hd⟩ := (cartanDecomposition A G R).1
  obtain ⟨⟨l, X⟩, hg⟩ := d.surjective g
  change d (l, X) = g at hg
  rw [hd] at hg
  rw [← hg, show (k : G) * R.cartanMap (l, X) = R.cartanMap (k * l, X) by
    simp only [R.cartanMap_apply, Subgroup.coe_mul, mul_assoc]]
  rw [B.cartanRadiusSq_cartanMap, B.cartanRadiusSq_cartanMap]

@[simp] theorem cartanRadiusSq_mul_compact (g : G) (k : R.maximalCompact) :
    B.cartanRadiusSq (g * (k : G)) = B.cartanRadiusSq g := by
  obtain ⟨d, hd⟩ := (cartanDecomposition A G R).1
  obtain ⟨⟨l, X⟩, hg⟩ := d.surjective g
  change d (l, X) = g at hg
  rw [hd] at hg
  let X' : R.pSpace := ⟨R.adjoint (↑(k⁻¹) : G) X, R.adjoint_mem_pSpace' k⁻¹ X.property⟩
  have hfac : R.cartanMap (l, X) * (k : G) = R.cartanMap (l * k, X') := by
    simp only [R.cartanMap_apply, Subgroup.coe_mul, X']
    rw [R.exp_adjoint_eq]
    simp only [Subgroup.coe_inv, inv_inv, mul_assoc, mul_inv_cancel_left]
  rw [← hg, hfac, B.cartanRadiusSq_cartanMap, B.cartanRadiusSq_cartanMap]
  exact B.adjoint_invariant _ _ _

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
