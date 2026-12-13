import Langlands.Representation.RealReductive.CartanSliceNormalizedNumerator
import Langlands.Representation.RealReductive.CartanExponentialDiscriminant
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Representation.RealReductive.ThetaStableCartanPolynomialBound

/-! # Uniform estimates on the regular set from local Cartan numerators -/

open Filter Set
open scoped Topology
noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup


attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable (𝔱) in
/-- The ambient logarithm of a point of the compact part of a Cartan, used near one. -/
def cartanCompactLog (k : R.cartanCompactPart 𝔱) : R.lieAlgebra :=
  R.expChart 1 ((k : R.zeroGroup) : G)

private theorem mem_realKAlgebra_of_cartan_exp (ht : R.IsThetaStableCartan 𝔱)
    (x : 𝔱) (hx : R.exp (x : R.lieAlgebra) ∈ R.maximalCompact) :
    (x : R.lieAlgebra) ∈ R.realKAlgebra := by
  obtain ⟨y, d, hy, hd, he⟩ := exists_cartan_compact_add_split ht x
  obtain ⟨Φ, hΦ⟩ := (cartanDecomposition A G R).1
  have h : ((⟨R.exp (y : R.lieAlgebra), R.exp_mem_maximalCompact hy⟩, ⟨d, hd⟩) : R.maximalCompact × R.pSpace) =
      (⟨R.exp (x : R.lieAlgebra), hx⟩, (0 : R.pSpace)) := by
    apply Φ.injective
    rw [hΦ, R.cartanMap_apply, R.cartanMap_apply, Submodule.coe_zero, R.exp_zero, mul_one]
    exact (R.cartanSlice_add 𝔱 ht.1 y d).symm.trans (congrArg (R.cartanSlice 𝔱) he)
  have hd0 : d = 0 := Subtype.ext (congrArg (fun p : R.maximalCompact × R.pSpace =>
    (p.2 : R.lieAlgebra)) h)
  rw [← he, hd0, add_zero]
  exact hy

set_option maxHeartbeats 800000 in
/-- On a neighborhood of one the ambient logarithm belongs to the compact Cartan
Lie algebra directions and is an inverse of the exponential. -/
theorem eventually_cartanCompactLog (ht : R.IsThetaStableCartan 𝔱) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in 𝓝 (1 : R.cartanCompactPart 𝔱),
      R.cartanCompactLog 𝔱 k ∈ 𝔱 ∧ R.cartanCompactLog 𝔱 k ∈ R.realKAlgebra ∧
      ‖R.cartanCompactLog 𝔱 k‖ ≤ r ∧ R.exp (R.cartanCompactLog 𝔱 k) = ((k : R.zeroGroup) : G) := by
  obtain ⟨Y, hY, _, hfix⟩ := R.exists_regular_exp_fixedSubalgebra_eq_cartan ht.1
  let f (k : R.cartanCompactPart 𝔱) : G := ((k : R.zeroGroup) : G)
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  have hf' : Tendsto f (𝓝 1) (𝓝 1) := hf.tendsto 1
  have h1 : (1 : G) ∈ (R.expChart 1).source := mem_chart_source R.lieAlgebra (1 : G)
  have h0 : (0 : R.lieAlgebra) ∈ (R.expChart 1).target := by
    rw [← R.expChart_self 1]
    exact (R.expChart 1).map_source h1
  have hlog : Tendsto (R.cartanCompactLog 𝔱) (𝓝 1) (𝓝 0) := by
    have H := ((R.expChart 1).continuousAt h1).tendsto.comp hf'
    rw [R.expChart_self] at H
    exact H
  have ha : Continuous (R.adjoint (R.exp Y)) :=
    (R.adjoint (R.exp Y)).toLinearMap.continuous_of_finiteDimensional
  have ham := (ha.tendsto' 0 0 (map_zero _)).comp hlog
  filter_upwards [hf' ((R.expChart 1).open_source.mem_nhds h1),
    ham ((R.expChart 1).open_target.mem_nhds h0),
    hlog (Metric.closedBall_mem_nhds _ hr)] with k hk had hkr
  let X := R.cartanCompactLog 𝔱 k
  have he : R.exp X = f k := by
    change R.exp (R.expChart 1 (f k)) = f k
    simpa only [R.expChart_symm_apply, one_mul] using (R.expChart 1).left_inv hk
  have hc : f k * R.exp Y = R.exp Y * f k := by
    have h := R.exp_adjoint_eq (f k) Y
    rw [show R.adjoint (f k) Y = Y from R.mem_cartanSubgroup.mp k.property.1 Y hY] at h
    exact (mul_inv_eq_iff_eq_mul.mp h.symm)
  have hX : X ∈ 𝔱 := by
    rw [← hfix, R.mem_fixedSubalgebra]
    apply (R.expChart 1).symm.injOn had ((R.expChart 1).map_source hk)
    change (R.expChart 1).symm (R.adjoint (R.exp Y) X) = (R.expChart 1).symm X
    rw [R.expChart_symm_apply, R.expChart_symm_apply, R.exp_adjoint_eq, he, ← hc,
      mul_inv_cancel_right]
  exact ⟨hX, R.mem_realKAlgebra_of_cartan_exp ht ⟨X, hX⟩
    (show R.exp X ∈ R.maximalCompact by rw [he]; exact k.property.2),
    mem_closedBall_zero_iff.mp hkr, he⟩

/-- Nearby points of the compact part have small Cartan logarithms relative to `k`. -/
theorem eventually_cartanCompactPart_eq_mul_slice (ht : R.IsThetaStableCartan 𝔱)
    (k : R.cartanCompactPart 𝔱) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ (b : R.cartanCompactPart 𝔱) in 𝓝 k, ∃ y : 𝔱, (y : R.lieAlgebra) ∈ R.realKAlgebra ∧ ‖y‖ ≤ r ∧
      ((b : R.zeroGroup) : G) = ((k : R.zeroGroup) : G) * R.cartanSlice 𝔱 y := by
  have hc : Continuous (fun b => k⁻¹ * b) := continuous_const.mul continuous_id
  filter_upwards [(hc.tendsto' k 1 (inv_mul_cancel k)).eventually
    (R.eventually_cartanCompactLog ht hr)] with b hb
  obtain ⟨hy, hyK, hyr, he⟩ := hb
  refine ⟨⟨_, hy⟩, hyK, hyr, ?_⟩
  rw [cartanSlice, he, Subgroup.coe_mul, Subgroup.coe_mul, InvMemClass.coe_inv,
    InvMemClass.coe_inv, mul_inv_cancel_left]

set_option maxHeartbeats 1000000 in
/-- One bound for the full regular part of a θ-stable Cartan, assuming local
numerators in a fixed list with nonpositive real rates on the split shifts. -/
theorem exists_bound_cartanSlice (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀)
    (C : WeightBasis (R.cartanSliceSubalgebra 𝔱)) {J : Type w} [Fintype J]
    (Λ : J → R.cartanSliceSubalgebra 𝔱 →ₗ[ℂ] ℂ) (θ : G → ℂ)
    (hloc : ∀ (b : R.cartanCompactPart 𝔱) (d : 𝔱), (d : R.lieAlgebra) ∈ R.pSpace →
      let g := ((b : R.zeroGroup) : G) * R.cartanSlice 𝔱 d
      R.IsRegular g → ∃ κ, R.HasCartanSliceNumerator B (C.rho X₀) g θ Λ κ ∧
        ∀ j, κ j ≠ 0 → (R.cartanSliceRestrictForm 𝔱 (Λ j) d).re ≤ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ R.regularCartanPart 𝔱,
      Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ M := by
  let F (g : G) := Real.sqrt |R.weylDiscriminant g| * ‖θ g‖
  let P (s : Set (R.cartanCompactPart 𝔱)) := ∃ M : ℝ, 0 ≤ M ∧ ∀ b ∈ s, ∀ d : 𝔱,
    (d : R.lieAlgebra) ∈ R.pSpace →
    let g := ((b : R.zeroGroup) : G) * R.cartanSlice 𝔱 d
    R.IsRegular g → F g ≤ M
  let : CompactSpace (R.cartanCompactPart 𝔱) :=
    isCompact_iff_compactSpace.mp (R.isCompact_cartanCompactPart 𝔱)
  have hb : P univ := by
    refine isCompact_univ.induction_on (p := P) ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨M, hM, hb⟩
      exact ⟨M, hM, fun b h => hb b (hst h)⟩
    · rintro s t ⟨M, hM, hs⟩ ⟨N, _, ht'⟩
      refine ⟨max M N, hM.trans (le_max_left _ _), ?_⟩
      rintro b (h | h) d hd g hg
      · exact (hs b h d hd hg).trans (le_max_left _ _)
      · exact (ht' b h d hd hg).trans (le_max_right _ _)
    · intro k _
      obtain ⟨r, hr, M, hM, hpatch⟩ := R.exists_bound_cartanSlice_patch B C k Λ h₀ ht θ hloc
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (R.eventually_cartanCompactPart_eq_mul_slice ht k hr),
        M, hM, ?_⟩
      rintro b ⟨y, hy, hyr, he⟩ d hd
      simp only [he, mul_assoc, ← R.cartanSlice_add 𝔱 ht.1]
      exact hpatch y hy hyr d hd
  obtain ⟨M, hM, hm⟩ := hb
  obtain ⟨e, he⟩ := R.exists_cartanSubgroupPolar ht
  refine ⟨M, hM, fun g hg => ?_⟩
  let a : R.cartanSubgroup 𝔱 := ⟨⟨g, h₀.symm ▸ Subgroup.mem_top g⟩, hg.1⟩
  obtain ⟨⟨k, X⟩, hk⟩ := e.surjective a
  have h : ((k : R.zeroGroup) : G) * R.exp X = g := by rw [← he, hk]
  have hd := R.mem_cartanSplitSubspace.mp X.property
  have hbound := hm k (mem_univ _) ⟨X, hd.1⟩ hd.2.1
  change R.IsRegular (((k : R.zeroGroup) : G) * R.exp X) →
    F (((k : R.zeroGroup) : G) * R.exp X) ≤ M at hbound
  rw [h] at hbound
  exact hbound hg.2

/-- Conjugation preserves every characteristic coefficient used for the discriminant. -/
theorem weylDiscriminant_conjugate (x g : G) :
    R.weylDiscriminant (x * g * x⁻¹) = R.weylDiscriminant g := by
  have he : (R.adjoint x).conj (R.adjointDifference g) = R.adjointDifference (x * g * x⁻¹) := by
    apply LinearMap.ext
    intro X
    simp only [LinearEquiv.conj_apply_apply, R.adjointDifference_apply, map_sub, map_mul, map_inv,
      LinearEquiv.mul_apply, LinearEquiv.apply_symm_apply]
    rfl
  unfold weylDiscriminant
  rw [R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference,
    R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference, ← he,
    LinearEquiv.charpoly_conj]

/-- Uniform numerator estimate from signed exponential germs on all θ-stable Cartans. -/
theorem exists_uniform_bound_of_cartanSliceNumerators (hR : R.IsInnerType)
    (h₀ : R.zeroGroup = ⊤) (θ : G → ℂ)
    (hconj : ∀ x g, R.IsRegular g → θ (x * g * x⁻¹) = θ g)
    (hloc : ∀ 𝔱, R.IsThetaStableCartan 𝔱 →
      ∃ (X₀ : R.cartanSliceSubalgebra 𝔱) (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀)
        (C : WeightBasis (R.cartanSliceSubalgebra 𝔱)) (J : Type w) (_ : Fintype J)
        (Λ : J → R.cartanSliceSubalgebra 𝔱 →ₗ[ℂ] ℂ),
        ∀ (b : R.cartanCompactPart 𝔱) (d : 𝔱), (d : R.lieAlgebra) ∈ R.pSpace →
          let g := ((b : R.zeroGroup) : G) * R.cartanSlice 𝔱 d
          R.IsRegular g → ∃ κ, R.HasCartanSliceNumerator B (C.rho X₀) g θ Λ κ ∧
            ∀ j, κ j ≠ 0 → (R.cartanSliceRestrictForm 𝔱 (Λ j) d).re ≤ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : G, R.IsRegular g →
      Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ M := by
  obtain ⟨s, _, _, hs, hcov⟩ := R.exists_finset_regularCartanPart hR h₀
  have hb (i : s) : ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ R.regularCartanPart i,
      Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ M := by
    obtain ⟨X₀, B, C, J, inst, Λ, h⟩ := hloc i (hs i i.property)
    exact R.exists_bound_cartanSlice h₀ (hs i i.property) B C Λ θ h
  choose c hc hbound using hb
  refine ⟨∑ i, c i, Finset.sum_nonneg fun i _ => hc i, fun g hg => ?_⟩
  obtain ⟨𝔱, h𝔱, x, hx, _⟩ := hcov g hg
  let i : s := ⟨𝔱, h𝔱⟩
  have h := hbound i _ hx
  rw [R.weylDiscriminant_conjugate, hconj x g hg] at h
  exact h.trans (Finset.single_le_sum (f := c) (fun j _ => hc j) (Finset.mem_univ i))

end Langlands.RealReductive.RealReductiveGroup
