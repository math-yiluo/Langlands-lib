import Langlands.Representation.RealReductive.CompactResidualPairing
import Langlands.Representation.RealReductive.CuspidalWeylProducts
/-! # Restriction and central sign of the compact residual weight -/
open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
variable {t : LieSubalgebra ℝ R.lieAlgebra} {S : Finset (t →ₗ[ℝ] ℂ)} {β : t →ₗ[ℝ] ℂ}
local notation "Δ" => ((insert β S : Finset _) : Set (t →ₗ[ℝ] ℂ))
local notation "Δ'" => ((insert (-β) S : Finset _) : Set (t →ₗ[ℝ] ℂ))
local notation "c" => R.compactCartanCorootEvaluation β
local notation "s" => R.compactCartanReflectWeight β
variable (hI : R.IsInnerType) (ht : R.IsCompactCartan t) (hs : β ∉ S) (hn : -β ∉ S)
  (ha : R.IsPositiveSystem t ((insert β S : Finset _) : Set _))
  (hb : R.IsPositiveSystem t ((insert (-β) S : Finset _) : Set _))

variable {lam : t →ₗ[ℝ] ℂ}

/-- The value of the shifted character at the compact coroot half-period. -/
def wallResidualSign (S : Finset (t →ₗ[ℝ] ℂ)) (β lam : t →ₗ[ℝ] ℂ) : ℂ :=
  Complex.exp (wallResidualWeight S β lam (Real.pi • R.compactCartanCorootGenerator β))

include ht ha in
theorem isAnalyticallyIntegral_wallResidualWeight (hl : R.IsHarishChandraParameter t lam) :
    R.IsAnalyticallyIntegral t (wallResidualWeight S β lam) := by
  obtain ⟨A,hA,_,hi⟩ := hl
  obtain ⟨P,hP,rfl⟩ := CuspidalWeyl.finite_system ht hA
  obtain ⟨Q,hQ,hQ'⟩ := CuspidalWeyl.finite_system ht ha
  have hw := CuspidalWeyl.change_integral ht hP hQ hi
  rw [hQ'] at hw
  refine (R.analyticallyIntegralForms t).add_mem hw ((R.analyticallyIntegralForms t).sum_mem ?_)
  intro γ hγ
  exact R.isAnalyticallyIntegral_of_isRoot ht (IsPositiveSystem.isRoot R t ha
    (Finset.mem_insert_of_mem (Finset.mem_filter.mp hγ).1))

include hI ht ha in
theorem wallResidualSign_sq (hl : R.IsHarishChandraParameter t lam) :
    wallResidualSign S β lam ^ 2 = 1 := by
  have hr := IsPositiveSystem.isRoot R t ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  obtain ⟨ξ,_,hd⟩ := isAnalyticallyIntegral_wallResidualWeight ht ha hl
  have he := hd _ 1 (R.compactCartanCorootGenerator_exp_period hI ht hr).symm
  rw [map_one, Units.val_one, ← smul_smul, two_smul, map_add, Complex.exp_add, ← sq] at he
  exact he.symm

private theorem twice_rho_finset (U : Finset (t →ₗ[ℝ] ℂ)) (y : t) :
    (2 : ℂ) * rho (U : Set _) y = ∑ γ ∈ U, γ y := by
  rw [rho, finsum_mem_coe_finset (fun γ => γ) U, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

include hI ht hs hn ha hb in
set_option maxHeartbeats 1300000 in
theorem wallResidualWeight_apply_of_zero (lam : t →ₗ[ℝ] ℂ) {y : t} (hy : β y = 0) :
    wallResidualWeight S β lam y = (lam - rho (wallOrthogonalRoots S β : Set (t →ₗ[ℝ] ℂ))) y := by
  have hr := IsPositiveSystem.isRoot R t ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  have hi := R.compactCartanReflectWeight_involutive ht hr
  have hm := fun {γ} (hγ : γ ∈ S) => compactCartanReflectWeight_mem_wall hI ht hs hn ha hb hγ
  have he : ∑ γ ∈ S with c γ < 0, γ y = ∑ γ ∈ wallPairedRoots S β, γ y := by
    refine Finset.sum_nbij' (s) (s) ?_ ?_ (fun γ _ => hi γ) (fun γ _ => hi γ) ?_
    · intro γ hγ
      obtain ⟨hγ,hneg⟩ := Finset.mem_filter.mp hγ
      exact Finset.mem_filter.mpr ⟨hm hγ, by
        rw [R.compactCartanCorootEvaluation_reflectWeight ht hr]; exact neg_pos.mpr hneg⟩
    · intro γ hγ
      obtain ⟨hγ,hpos⟩ := Finset.mem_filter.mp hγ
      exact Finset.mem_filter.mpr ⟨hm hγ, by
        rw [R.compactCartanCorootEvaluation_reflectWeight ht hr]; exact neg_neg_of_pos hpos⟩
    · intro γ _
      rw [R.compactCartanReflectWeight_apply, LinearMap.sub_apply, LinearMap.smul_apply, hy,
        smul_zero, sub_zero]
  have hu : (S.filter fun γ => ¬c γ = 0) = wallPairedRoots S β ∪ S.filter (fun γ => c γ < 0) := by
    ext γ
    simp only [wallPairedRoots, Finset.mem_union, Finset.mem_filter, ← and_or_left]
    rw [or_comm, ← ne_iff_lt_or_gt]
  have hd : Disjoint (wallPairedRoots S β) (S.filter (fun γ => c γ < 0)) := by
    refine Finset.disjoint_left.mpr fun γ hp hn => ?_
    exact (Finset.mem_filter.mp hp).2.not_gt (Finset.mem_filter.mp hn).2
  have hsum : (2 : ℂ) * rho Δ y = 2 * rho (wallOrthogonalRoots S β : Set (t →ₗ[ℝ] ℂ)) y +
      2 * ∑ γ ∈ wallPairedRoots S β, γ y := by
    rw [twice_rho_finset, twice_rho_finset, Finset.sum_insert hs, hy, zero_add,
      ← Finset.sum_filter_add_sum_filter_not S (fun γ => c γ = 0), hu, Finset.sum_union hd, he,
      two_mul]
    rfl
  rw [wallResidualWeight, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.sum_apply]
  linear_combination -hsum / 2

include ht ha in
theorem wallOrthogonalRoot_generator_eq_zero {γ : t →ₗ[ℝ] ℂ} (hγ : γ ∈ wallOrthogonalRoots S β) :
    γ (R.compactCartanCorootGenerator β) = 0 := by
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hγ
  have hr := IsPositiveSystem.isRoot R t ha (show γ ∈ Δ from Finset.mem_insert_of_mem hm)
  exact Complex.ext ((compactCartanRootNegation R t ht γ hr).1 _)
    ((R.compactCartanCorootEvaluation_eq_im_generator β γ).symm.trans he)

include ht ha in
theorem exists_wall_logarithm_split {x : t} (hx : Complex.exp (β x) = 1) :
    ∃ (y : t) (n : ℤ), β y = 0 ∧ x = y + n • (Real.pi • R.compactCartanCorootGenerator β) := by
  obtain ⟨n,he⟩ := Complex.exp_eq_one_iff.mp hx
  have hr := IsPositiveSystem.isRoot R t ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  refine ⟨x - n • (Real.pi • R.compactCartanCorootGenerator β), n, ?_, (sub_add_cancel _ _).symm⟩
  rw [map_sub, map_zsmul, map_smul, compactCartanCorootGenerator_value ht hr,
    Complex.real_smul, zsmul_eq_mul, he]
  ring

/-- A single compact normalized character term for the orthogonal root system. -/
def wallKernelTerm (S : Finset (t →ₗ[ℝ] ℂ)) (β lam : t →ₗ[ℝ] ℂ) (y : t) : ℂ :=
  Complex.exp ((lam - rho (wallOrthogonalRoots S β : Set (t →ₗ[ℝ] ℂ))) y) *
    ∏ γ ∈ wallOrthogonalRoots S β,
      (‖1 - Complex.exp (-(γ y))‖ : ℂ) / (1 - Complex.exp (-(γ y)))

include hI ht hs hn ha hb in
set_option maxHeartbeats 1300000 in
theorem compactWallResidualTerm_eq_kernel (lam : t →ₗ[ℝ] ℂ) {x y : t} (n : ℤ)
    (hy : β y = 0) (he : x = y + n • (Real.pi • R.compactCartanCorootGenerator β))
    (hd : compactWallResidualDenominator S β x ≠ 0) :
    compactWallResidualTerm S β lam x =
      (-1 : ℂ) ^ (wallPairedRoots S β).card * wallResidualSign S β lam ^ n *
        wallKernelTerm S β lam y := by
  have hr := IsPositiveSystem.isRoot R t ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  have hx : Complex.exp (β x) = 1 := by
    rw [he, map_add, hy, zero_add, map_zsmul, map_smul,
      compactCartanCorootGenerator_value ht hr, Complex.real_smul, zsmul_eq_mul]
    exact Complex.exp_eq_one_iff.mpr ⟨n, by ring⟩
  have hw : Complex.exp (wallResidualWeight S β lam x) =
      Complex.exp ((lam - rho (wallOrthogonalRoots S β : Set (t →ₗ[ℝ] ℂ))) y) *
        wallResidualSign S β lam ^ n := by
    rw [he, map_add, wallResidualWeight_apply_of_zero hI ht hs hn ha hb lam hy,
      map_zsmul, zsmul_eq_mul, Complex.exp_add, Complex.exp_int_mul]
    rfl
  have hp (γ : t →ₗ[ℝ] ℂ) (hγ : γ ∈ wallOrthogonalRoots S β) : γ x = γ y := by
    rw [he, map_add, map_zsmul, map_smul, wallOrthogonalRoot_generator_eq_zero ht ha hγ,
      smul_zero, smul_zero, add_zero]
  rw [compactWallResidualTerm_eq_orthogonal hI ht hs hn ha hb lam x hx hd, hw, wallKernelTerm]
  have hprod (f : ℂ → ℂ) : ∏ γ ∈ wallOrthogonalRoots S β, f (γ x) =
      ∏ γ ∈ wallOrthogonalRoots S β, f (γ y) := Finset.prod_congr rfl fun γ hγ => congrArg f (hp γ hγ)
  rw [hprod (fun z => (‖1 - Complex.exp (-z)‖ : ℂ) / (1 - Complex.exp (-z)))]
  ring

end RealReductiveGroup
end Langlands.RealReductive
