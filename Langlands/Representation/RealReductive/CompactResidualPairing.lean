import Langlands.Representation.RealReductive.AdjacentWallResidual
import Langlands.Representation.RealReductive.CompactCartanReflectionList
/-! # Pairing of the nonorthogonal factors on a compact wall -/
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

/-- The positive roots orthogonal to the distinguished coroot. -/
def wallOrthogonalRoots (S : Finset (t →ₗ[ℝ] ℂ)) (β : t →ₗ[ℝ] ℂ) :=
  S.filter (fun γ => R.compactCartanCorootEvaluation β γ = 0)

/-- Choose one from each pair exchanged by the reflection, using positive coroot evaluation. -/
def wallPairedRoots (S : Finset (t →ₗ[ℝ] ℂ)) (β : t →ₗ[ℝ] ℂ) :=
  S.filter (fun γ => 0 < R.compactCartanCorootEvaluation β γ)

/-- Parameter after absorbing the phases of the paired factors. -/
def wallResidualWeight (S : Finset (t →ₗ[ℝ] ℂ)) (β lam : t →ₗ[ℝ] ℂ) :=
  lam - rho ((insert β S : Finset _) : Set _) + ∑ γ ∈ wallPairedRoots S β, γ

variable (hI : R.IsInnerType) (ht : R.IsCompactCartan t) (hs : β ∉ S) (hn : -β ∉ S)
  (ha : R.IsPositiveSystem t ((insert β S : Finset _) : Set _))
  (hb : R.IsPositiveSystem t ((insert (-β) S : Finset _) : Set _))

include hI ht hs hn ha hb in
set_option maxHeartbeats 1200000 in
theorem compactCartanReflectWeight_mem_wall {γ : t →ₗ[ℝ] ℂ} (hγ : γ ∈ S) : s γ ∈ S := by
  have hr := IsPositiveSystem.isRoot R t ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  have hg := IsPositiveSystem.isRoot R t ha (show γ ∈ Δ from Finset.mem_insert_of_mem hγ)
  have href := R.isRoot_compactCartanReflectWeight hI ht hr hg
  have he := R.compactCartanReflectWeight_self ht hr
  have hi := R.compactCartanReflectWeight_involutive ht hr
  have hv (X : t) : (s γ X).im = (γ X).im - c γ * (β X).im := by
    simp [compactCartanReflectWeight_apply, Complex.real_smul]
  rcases le_total (c γ) 0 with h | h
  · obtain ⟨X,_,hx⟩ := ha
    have H (a : t →ₗ[ℝ] ℂ) : a ∈ insert β S ↔ R.IsRoot t a ∧ 0 < (a X).im :=
      Set.ext_iff.mp hx a
    have hp := ((H β).mp (Finset.mem_insert_self _ _)).2
    have hq := ((H γ).mp (Finset.mem_insert_of_mem hγ)).2
    have hmem := (H (s γ)).mpr ⟨href, by rw [hv]; exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h hp.le) hq)⟩
    refine (Finset.mem_insert.mp hmem).resolve_left fun e => hn ?_
    have heq : γ = -β := (hi γ).symm.trans ((congrArg (s) e).trans he)
    exact heq ▸ hγ
  · obtain ⟨X,_,hx⟩ := hb
    have H (a : t →ₗ[ℝ] ℂ) : a ∈ insert (-β) S ↔ R.IsRoot t a ∧ 0 < (a X).im :=
      Set.ext_iff.mp hx a
    have hp := ((H (-β)).mp (Finset.mem_insert_self _ _)).2
    rw [LinearMap.neg_apply, Complex.neg_im, neg_pos] at hp
    have hq := ((H γ).mp (Finset.mem_insert_of_mem hγ)).2
    have hmem := (H (s γ)).mpr ⟨href, by rw [hv]; exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos h hp.le) hq)⟩
    refine (Finset.mem_insert.mp hmem).resolve_left fun e => hs ?_
    have heq : γ = β := hi.injective (e.trans he.symm)
    exact heq ▸ hγ

include hI ht hs hn ha hb in
theorem wall_product_pair (f : (t →ₗ[ℝ] ℂ) → ℂ) :
    ∏ γ ∈ S, f γ = (∏ γ ∈ wallOrthogonalRoots S β, f γ) *
      ∏ γ ∈ wallPairedRoots S β, f γ * f (s γ) := by
  have hr := IsPositiveSystem.isRoot R t ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  have hi := R.compactCartanReflectWeight_involutive ht hr
  have hm := fun {γ} (hγ : γ ∈ S) => compactCartanReflectWeight_mem_wall hI ht hs hn ha hb hγ
  have he : (wallPairedRoots S β).image (s) = S.filter (fun γ => c γ < 0) := by
    ext γ
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨δ,hδ,rfl⟩
      obtain ⟨hδ,hpos⟩ := Finset.mem_filter.mp hδ
      exact ⟨hm hδ, by rw [R.compactCartanCorootEvaluation_reflectWeight ht hr]; exact neg_neg_of_pos hpos⟩
    · rintro ⟨hγ,hneg⟩
      exact ⟨s γ, Finset.mem_filter.mpr ⟨hm hγ, by
        rw [R.compactCartanCorootEvaluation_reflectWeight ht hr]; exact neg_pos.mpr hneg⟩, hi γ⟩
  have hun : (S.filter fun γ => ¬c γ = 0) = wallPairedRoots S β ∪ S.filter (fun γ => c γ < 0) := by
    ext γ
    simp only [wallPairedRoots, Finset.mem_union, Finset.mem_filter, ← and_or_left]
    rw [or_comm, ← ne_iff_lt_or_gt]
  have hd : Disjoint (wallPairedRoots S β) (S.filter (fun γ => c γ < 0)) := by
    refine Finset.disjoint_left.mpr fun γ hp hn => ?_
    exact (Finset.mem_filter.mp hp).2.not_gt (Finset.mem_filter.mp hn).2
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun γ => c γ = 0), hun, Finset.prod_union hd,
    ← he, Finset.prod_image hi.injective.injOn, Finset.prod_mul_distrib]
  rfl

private theorem pair_phase (a : ℂ) (ha : a.re = 0) (hn : 1 - Complex.exp (-a) ≠ 0) :
    let d := 1 - Complex.exp (-a)
    ((‖d‖ : ℂ) / d) * ((‖d‖ : ℂ) / d) = -Complex.exp a := by
  let d := 1 - Complex.exp (-a)
  have he : starRingEnd ℂ d = -Complex.exp a * d := by
    have hc : starRingEnd ℂ a = -a := by apply Complex.ext <;> simp [ha]
    unfold d
    rw [map_sub, map_one, ← Complex.exp_conj, map_neg, hc, neg_neg, Complex.exp_neg,
      neg_mul, mul_sub, mul_one, mul_inv_cancel₀ (Complex.exp_ne_zero _), neg_sub]
  change ((‖d‖ : ℂ) / d) * ((‖d‖ : ℂ) / d) = _
  rw [div_mul_div_comm, ← sq, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, he, mul_left_comm, mul_div_cancel_right₀ _ (mul_ne_zero hn hn)]

include hI ht in
theorem exp_compactCartanReflectWeight_eq_of_period {x : t} (hx : Complex.exp (β x) = 1)
    (hr : R.IsRoot t β) {γ : t →ₗ[ℝ] ℂ} (hγ : R.IsRoot t γ) :
    Complex.exp (s γ x) = Complex.exp (γ x) := by
  obtain ⟨n,he⟩ := R.exists_int_compactCartanCorootEvaluation_of_isRoot hI ht hr hγ
  rw [R.compactCartanReflectWeight_apply, LinearMap.sub_apply, LinearMap.smul_apply, he,
    Complex.real_smul, Complex.ofReal_intCast, Complex.exp_sub, Complex.exp_int_mul, hx, one_zpow, div_one]

include hI ht hs hn ha hb in
set_option maxHeartbeats 1500000 in
/-- The nonorthogonal pairs contribute a sign and a shift of the character,
leaving exactly the factors with zero coroot evaluation. -/
theorem compactWallResidualTerm_eq_orthogonal (lam : t →ₗ[ℝ] ℂ) (x : t)
    (hx : Complex.exp (β x) = 1) (hd : compactWallResidualDenominator S β x ≠ 0) :
    compactWallResidualTerm S β lam x =
      (-1 : ℂ) ^ (wallPairedRoots S β).card * Complex.exp (wallResidualWeight S β lam x) *
        ∏ γ ∈ wallOrthogonalRoots S β,
          (‖1 - Complex.exp (-(γ x))‖ : ℂ) / (1 - Complex.exp (-(γ x))) := by
  let f (γ : t →ₗ[ℝ] ℂ) := 1 - Complex.exp (-(γ x))
  let g (γ : t →ₗ[ℝ] ℂ) := (‖f γ‖ : ℂ) / f γ
  have hr := IsPositiveSystem.isRoot R t ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  have hf : ∀ γ ∈ S, f γ ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hd)
  have he : ∏ γ ∈ wallPairedRoots S β, g γ * g (s γ) =
      (-1 : ℂ) ^ (wallPairedRoots S β).card * ∏ γ ∈ wallPairedRoots S β, Complex.exp (γ x) := by
    rw [← Finset.prod_neg]
    refine Finset.prod_congr rfl fun γ hγ => ?_
    have hm := (Finset.mem_filter.mp hγ).1
    have hg := IsPositiveSystem.isRoot R t ha (show γ ∈ Δ from Finset.mem_insert_of_mem hm)
    have hfg : f (s γ) = f γ := by
      simp only [f, Complex.exp_neg, exp_compactCartanReflectWeight_eq_of_period hI ht hx hr hg]
    unfold g
    rw [hfg]
    exact pair_phase (γ x) ((compactCartanRootNegation R t ht γ hg).1 x) (hf γ hm)
  have hD : compactWallResidualTerm S β lam x =
      (∏ γ ∈ S, g γ) * Complex.exp ((lam - rho Δ) x) := by
    change (↑‖Complex.exp (rho Δ x) * ∏ γ ∈ S, f γ‖ : ℂ) /
      (Complex.exp (rho Δ x) * ∏ γ ∈ S, f γ) * Complex.exp (lam x) = _
    unfold g
    rw [norm_mul, Complex.norm_exp, R.rho_re_eq_zero ht ha, Real.exp_zero, one_mul,
      norm_prod, Complex.ofReal_prod, Finset.prod_div_distrib, LinearMap.sub_apply, Complex.exp_sub]
    ring
  rw [hD, wall_product_pair hI ht hs hn ha hb, he, wallResidualWeight, LinearMap.add_apply,
    LinearMap.sum_apply, Complex.exp_add, Complex.exp_sum]
  unfold g f
  ring

end RealReductiveGroup
end Langlands.RealReductive
