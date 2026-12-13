import Langlands.Representation.RealReductive.CartanSliceDiscriminant
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanExponentialTubeBound
import Langlands.Algebra.HarishChandra.ShiftedCartanProjection

/-! # The Weyl numerator based at a compact point of a Cartan subgroup -/
noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup


attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "H" => R.cartanSliceSubalgebra 𝔱

variable {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀)

variable (C : WeightBasis (R.cartanSliceSubalgebra 𝔱))

set_option maxHeartbeats 800000 in
/-- The restriction of twice the positive half-sum cancels all negative slice weights. -/
theorem twice_cartanSliceRestrictForm_rho (ht : R.IsCartanSubalgebra 𝔱) (x : 𝔱) :
    2 * R.cartanSliceRestrictForm 𝔱 (C.rho X₀) x =
      -∑ i : B.NegativeLetterIndex, R.cartanSliceWeight B i x := by
  let D : WeightBasis H :=
    { n := B.n
      b := B.b
      w := fun i => weightForm (B.weightSpace_ne_bot i)
      mem := B.mem
      line := fun i j hi hij => B.line i j hi (congrArg DFunLike.coe hij) }
  let S := Finset.univ.filter fun i => 0 < (D.w i X₀).re
  have hn (i : B.NegativeLetterIndex) : ⇑(D.w i) ≠ 0 :=
    D.ne_zero_of_re_ne_zero (X := X₀) (ne_of_lt i.2)
  have hC := R.isSplitCartan_cartanSliceSubalgebra 𝔱 ht
  choose p hp using fun i : B.NegativeLetterIndex => D.exists_neg hC i (hn i)
  have hsum : ∑ i : B.NegativeLetterIndex, -D.w i = ∑ j ∈ S, D.w j := by
    refine Finset.sum_nbij p (fun i _ => ?_) (fun i _ j _ he => ?_) (fun j hj => ?_)
      (fun i _ => (hp i).symm)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hp, LinearMap.neg_apply, Complex.neg_re]
      exact neg_pos.mpr i.2
    · apply Subtype.ext
      apply D.line _ _ (hn i)
      exact neg_injective (by rw [← hp, ← hp, he])
    · have hpos := (Finset.mem_filter.mp hj).2
      obtain ⟨a, ha⟩ := D.exists_neg hC j (D.ne_zero_of_re_ne_zero (X := X₀) hpos.ne')
      have hn' : (D.w a X₀).re < 0 := by
        rw [ha, LinearMap.neg_apply, Complex.neg_re]
        exact neg_neg_of_pos hpos
      let i : B.NegativeLetterIndex := ⟨a, hn'⟩
      refine ⟨i, Finset.mem_univ _, Eq.symm (D.line j (p i)
        (D.ne_zero_of_re_ne_zero (X := X₀) hpos.ne') ?_)⟩
      rw [hp, show D.w i = -D.w j from ha, neg_neg]
  have he : (2 : ℂ) • C.rho X₀ = -∑ i : B.NegativeLetterIndex, D.w i := by
    rw [C.rho_eq D, WeightBasis.rho, smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0),
      ← Finset.sum_neg_distrib]
    exact hsum.symm
  have he' := LinearMap.congr_fun he (R.cartanSliceEquiv 𝔱 (1 ⊗ₜ[ℝ] x))
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.neg_apply, LinearMap.sum_apply] at he'
  exact he'

theorem norm_cartanRootCharacter_compactPart (α : 𝔱 →ₗ[ℝ] ℂ) (k : R.cartanCompactPart 𝔱) :
    ‖(R.cartanRootCharacter 𝔱 α ⟨k, k.property.1⟩ : ℂ)‖ = 1 := by
  let : CompactSpace (R.cartanCompactPart 𝔱) :=
    isCompact_iff_compactSpace.mp (R.isCompact_cartanCompactPart 𝔱)
  let incl : R.cartanCompactPart 𝔱 →* R.cartanSubgroup 𝔱 := Subgroup.inclusion inf_le_left
  have hi : Continuous incl := continuous_subtype_val.subtype_mk _
  let ξ := (R.cartanRootCharacter 𝔱 α).comp incl
  let f (z : R.cartanCompactPart 𝔱) := ‖(ξ z : ℂ)‖
  have hf : Continuous f :=
    (Units.continuous_val.comp ((R.continuous_cartanRootCharacter 𝔱 α).comp hi)).norm
  obtain ⟨M, hM⟩ := (isCompact_range hf).bddAbove
  have hle (z : R.cartanCompactPart 𝔱) : f z ≤ 1 := by
    by_contra! hz
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt M hz
    have hb : f (z ^ m) ≤ M := hM ⟨z ^ m, rfl⟩
    simp only [f, map_pow, Units.val_pow_eq_pow_val, norm_pow] at hb
    exact hm.not_ge hb
  have hi' := hle k⁻¹
  simp only [f, map_inv, Units.val_inv_eq_inv_val, norm_inv] at hi'
  exact le_antisymm (hle k) ((inv_le_one₀ (norm_pos_iff.mpr (ξ k).ne_zero)).mp hi')

variable (k : R.cartanCompactPart 𝔱)
local notation "k₀" => ((k : R.zeroGroup) : G)

/-- Normalized numerator on the whole additive slice based at `k`. -/
def cartanSliceNormalizedNumerator (θ : G → ℂ) (x : 𝔱) : ℂ :=
  Complex.exp (R.cartanSliceRestrictForm 𝔱 (C.rho X₀) x) *
    (∏ i : B.NegativeLetterIndex,
      (1 - R.cartanSliceAdjointEigenvalue B (k₀ * R.cartanSlice 𝔱 x) i)) *
    θ (k₀ * R.cartanSlice 𝔱 x)

private theorem eigenvalue_compact_slice (ht : R.IsThetaStableCartan 𝔱) (x : 𝔱)
    (i : B.NegativeLetterIndex) :
    R.cartanSliceAdjointEigenvalue B (k₀ * R.cartanSlice 𝔱 x) i =
      (R.cartanRootCharacter 𝔱 (R.cartanSliceWeight B i) ⟨k, k.property.1⟩ : ℂ) *
        Complex.exp (R.cartanSliceWeight B i x) := by
  rw [R.cartanSliceAdjointEigenvalue_mul_cartanSlice B ht.1
    (R.mem_cartanSubgroup.mp k.property.1),
    ← R.cartanSliceAdjointEigenvalue_eq_rootCharacter B ht]
  rfl

private theorem exists_cartanSlice_subgroup (h₀ : R.zeroGroup = ⊤)
    (ht : R.IsThetaStableCartan 𝔱) (x : 𝔱) :
    ∃ g : R.cartanSubgroup 𝔱, ((g : R.zeroGroup) : G) = k₀ * R.cartanSlice 𝔱 x := by
  have hmem : ∀ z : G, z ∈ R.zeroGroup := by rw [h₀]; exact fun z => Subgroup.mem_top z
  exact ⟨⟨⟨_, hmem _⟩, R.mem_cartanSubgroup.mpr
    (R.adjoint_mul_cartanSlice_fixes ht.1 (R.mem_cartanSubgroup.mp k.property.1) x)⟩, rfl⟩

theorem isRegular_compact_slice_iff (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (x : 𝔱) : R.IsRegular (k₀ * R.cartanSlice 𝔱 x) ↔ ∀ i : B.NegativeLetterIndex,
    Complex.exp (R.cartanSliceWeight B i x) ≠
      (R.cartanRootCharacter 𝔱 (R.cartanSliceWeight B i) ⟨k, k.property.1⟩ : ℂ)⁻¹ := by
  obtain ⟨g, hg⟩ := R.exists_cartanSlice_subgroup k h₀ ht x
  rw [← hg, R.isRegular_iff_sliceEigenvalue_ne B ht, hg]
  refine forall_congr' fun i => ?_
  rw [R.eigenvalue_compact_slice B k ht, mul_comm]
  exact not_congr (mul_eq_one_iff_eq_inv₀ (Units.ne_zero _))

set_option maxHeartbeats 800000 in
theorem norm_cartanSliceNormalizedNumerator (h₀ : R.zeroGroup = ⊤)
    (ht : R.IsThetaStableCartan 𝔱) (θ : G → ℂ) (x : 𝔱) :
    ‖R.cartanSliceNormalizedNumerator B C k θ x‖ =
      Real.sqrt |R.weylDiscriminant (k₀ * R.cartanSlice 𝔱 x)| * ‖θ (k₀ * R.cartanSlice 𝔱 x)‖ := by
  obtain ⟨g, hg⟩ := R.exists_cartanSlice_subgroup k h₀ ht x
  have hnorm := R.norm_sliceProduct B ht g
  rw [hg] at hnorm
  have hprod : (∏ i : B.NegativeLetterIndex,
      ‖R.cartanSliceAdjointEigenvalue B (k₀ * R.cartanSlice 𝔱 x) i‖) =
      Real.exp (∑ i : B.NegativeLetterIndex, (R.cartanSliceWeight B i x).re) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [R.eigenvalue_compact_slice B k ht, norm_mul,
      R.norm_cartanRootCharacter_compactPart, one_mul, Complex.norm_exp]
  have he := congrArg Complex.re (R.twice_cartanSliceRestrictForm_rho B C ht.1 x)
  simp only [two_mul, Complex.add_re, Complex.neg_re, Complex.re_sum] at he
  have hcan : Real.exp (R.cartanSliceRestrictForm 𝔱 (C.rho X₀) x).re *
      Real.sqrt (Real.exp (∑ i : B.NegativeLetterIndex, (R.cartanSliceWeight B i x).re)) = 1 := by
    rw [← Real.exp_half, ← Real.exp_add, show (R.cartanSliceRestrictForm 𝔱 (C.rho X₀) x).re +
      (∑ i : B.NegativeLetterIndex, (R.cartanSliceWeight B i x).re) / 2 = 0 by linarith,
      Real.exp_zero]
  rw [cartanSliceNormalizedNumerator, norm_mul, norm_mul, Complex.norm_exp, hnorm, hprod,
    mul_left_comm, hcan, mul_one]

open Filter
open scoped _root_.Topology

variable {J : Type*} [Fintype J] (Λ : J → R.cartanSliceSubalgebra 𝔱 →ₗ[ℂ] ℂ)

set_option maxHeartbeats 800000 in
theorem cartanSliceNormalizedNumerator_germ (ht : R.IsCartanSubalgebra 𝔱)
    {θ : G → ℂ} {x : 𝔱} {κ : J → ℂ}
    (h : R.HasCartanSliceNumerator B (C.rho X₀) (k₀ * R.cartanSlice 𝔱 x) θ Λ κ) :
    R.cartanSliceNormalizedNumerator B C k θ =ᶠ[𝓝 x]
      schmidCartanWallExpansion (fun j => R.cartanSliceRestrictForm 𝔱 (Λ j))
        (fun j => Complex.exp (R.cartanSliceRestrictForm 𝔱 (C.rho X₀) x) * κ j /
          Complex.exp (R.cartanSliceRestrictForm 𝔱 (Λ j) x)) := by
  have htend : Tendsto (fun z : 𝔱 => z - x) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun z : 𝔱 => z - x) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto x
  unfold HasCartanSliceNumerator at h
  filter_upwards [htend.eventually h] with z hz
  generalize he : z - x = t at hz
  have he' : z = x + t := by rw [← he, add_sub_cancel]
  rw [he', cartanSliceNormalizedNumerator, map_add, Complex.exp_add, R.cartanSlice_add 𝔱 ht,
    ← mul_assoc k₀, mul_assoc (Complex.exp _) (Complex.exp _), mul_assoc (Complex.exp _),
    hz, Finset.mul_sum, schmidCartanWallExpansion]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, Complex.exp_add, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

set_option maxHeartbeats 1000000 in
/-- The nonpositive-rate condition in the local numerator gives a bound for all
split shifts while the compact base point varies in a small exponential patch. -/
theorem exists_bound_cartanSlice_patch (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (θ : G → ℂ)
    (hloc : ∀ (b : R.cartanCompactPart 𝔱) (d : 𝔱), (d : R.lieAlgebra) ∈ R.pSpace →
      let g := ((b : R.zeroGroup) : G) * R.cartanSlice 𝔱 d
      R.IsRegular g → ∃ κ, R.HasCartanSliceNumerator B (C.rho X₀) g θ Λ κ ∧
        ∀ j, κ j ≠ 0 → (R.cartanSliceRestrictForm 𝔱 (Λ j) d).re ≤ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ y : 𝔱, (y : R.lieAlgebra) ∈ R.realKAlgebra →
      ‖y‖ ≤ r → ∀ d : 𝔱, (d : R.lieAlgebra) ∈ R.pSpace →
      let g := k₀ * R.cartanSlice 𝔱 (y + d)
      R.IsRegular g → Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ M := by
  let U := R.realKAlgebra.toSubmodule.comap 𝔱.toSubmodule.subtype
  let D := R.pSpace.comap 𝔱.toSubmodule.subtype
  let α (i : B.NegativeLetterIndex) := R.cartanSliceWeight B i
  let a (i : B.NegativeLetterIndex) :=
    (R.cartanRootCharacter 𝔱 (α i) ⟨k, k.property.1⟩ : ℂ)⁻¹
  have him (d : 𝔱) (hd : d ∈ D) (i : B.NegativeLetterIndex) : (α i d).im = 0 :=
    cartanRoot_im_eq_zero_of_mem_pSpace ht (R.isCartanRoot_sliceWeight B i) d hd
  have hb := exists_bound_of_cartanExponentialTube α a (fun i => inv_ne_zero (Units.ne_zero _))
    (fun j => R.cartanSliceRestrictForm 𝔱 (Λ j)) (R.cartanSliceNormalizedNumerator B C k θ)
    U.convex D.convex him
  have hreg := R.isRegular_compact_slice_iff B k h₀ ht
  specialize hb (by
    intro y hy d hd hne
    obtain ⟨z, hz⟩ := R.exists_cartanSlice_subgroup k h₀ ht y
    have hzk : (z : R.zeroGroup) ∈ R.cartanCompactPart 𝔱 := by
      refine ⟨z.property, ?_⟩
      change ((z : R.zeroGroup) : G) ∈ R.maximalCompact
      rw [hz]
      exact R.maximalCompact.mul_mem k.property.2 (R.exp_mem_maximalCompact hy)
    have h := hloc ⟨z, hzk⟩ d hd
    change R.IsRegular (((z : R.zeroGroup) : G) * R.cartanSlice 𝔱 d) → _ at h
    simp only [hz, mul_assoc, ← R.cartanSlice_add 𝔱 ht.1] at h
    obtain ⟨κ, hg, hs⟩ := h ((hreg _).mpr hne)
    refine ⟨_, R.cartanSliceNormalizedNumerator_germ B C k Λ ht.1 hg, fun j hj => hs j ?_⟩
    intro hzero
    exact hj (by rw [hzero, mul_zero, zero_div]))
  obtain ⟨r, hr, M, hM, hbound⟩ := hb
  refine ⟨r, hr, M, hM, fun y hy hyr d hd hg => ?_⟩
  have he := hbound y hy hyr d hd ((hreg _).mp hg)
  rw [R.norm_cartanSliceNormalizedNumerator B C k h₀ ht] at he
  exact he

end Langlands.RealReductive.RealReductiveGroup
