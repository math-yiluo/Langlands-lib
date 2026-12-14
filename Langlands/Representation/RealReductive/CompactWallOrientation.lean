import Langlands.Representation.RealReductive.AdjacentWallCompactSum
import Langlands.Representation.RealReductive.CompactCartanCorootPeriod

/-! # The oriented coroot condition for adjacent limits -/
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

open private rootPairing_self_pos from Langlands.Representation.RealReductive.CompactCartanRhoDominance

variable {t : LieSubalgebra ℝ R.lieAlgebra}

private theorem imaginary_ext {x y : t}
    (he : ∀ a : t →ₗ[ℝ] ℂ, (∀ X, (a X).re = 0) → (a x).im = (a y).im) : x = y := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro l
  let a := Complex.I • (Complex.ofRealCLM.toLinearMap.comp l)
  have ea (z : t) : a z = Complex.I * l z := rfl
  have h := he a (by intro z; simp [ea])
  rw [map_sub, sub_eq_zero]
  simpa only [ea, Complex.I_mul_im, Complex.ofReal_re] using h

theorem compactCartanCorootGenerator_neg (ht : R.IsCompactCartan t) (γ : t →ₗ[ℝ] ℂ) :
    R.compactCartanCorootGenerator (-γ) = -R.compactCartanCorootGenerator γ := by
  simp only [compactCartanCorootGenerator, rootPairing, R.corootVector_neg ht.2,
    LinearMap.neg_apply, map_neg, neg_neg, smul_neg]

private theorem generator_pos (ht : R.IsCompactCartan t) {A : Set (t →ₗ[ℝ] ℂ)}
    (hA : R.IsPositiveSystem t A) {γ : t →ₗ[ℝ] ℂ} (hγ : γ ∈ A) :
    0 < ((2 • rho A) (R.compactCartanCorootGenerator γ)).im := by
  rw [← R.compactCartanCorootEvaluation_eq_im_generator, R.compactCartanCorootEvaluation_apply]
  exact mul_pos (div_pos (by norm_num) (rootPairing_self_pos R ht (IsPositiveSystem.isRoot R t hA hγ)))
    (R.isStrictlyDominant_two_rho ht hA γ hγ)

/-- The inverse image of a compact Cartan vector by a compact Weyl representative. -/
def discreteSeriesWeylInverse (ht : R.IsCompactCartan t) (j : R.compactWeylGroup t) :
    t ≃ₗ⁅ℝ⁆ t :=
  (R.cartanConjLieEquiv (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht j.out)).symm

namespace RealCartanRootTriple

/-- Orientation relative to a distinguished compact coroot generator. -/
def corootOrientation (β : t →ₗ[ℝ] ℂ) (Y : t) : ℂ :=
  (if Y = -R.compactCartanCorootGenerator β then 1 else 0) -
    (if Y = R.compactCartanCorootGenerator β then 1 else 0)

set_option maxHeartbeats 1300000 in
theorem wallJump_eq_corootOrientation (ht : R.IsCompactCartan t)
    {S : Finset (t →ₗ[ℝ] ℂ)} {β γ : t →ₗ[ℝ] ℂ}
    (hA : R.IsPositiveSystem t ((insert β S : Finset _) : Set _))
    (hB : R.IsPositiveSystem t ((insert (-β) S : Finset _) : Set _)) (hγ : R.IsRoot t γ) :
    wallJump ((2 • rho ((insert β S : Finset _) : Set _)) (R.compactCartanCorootGenerator γ)).im
      ((2 • rho ((insert (-β) S : Finset _) : Set _)) (R.compactCartanCorootGenerator γ)).im =
        corootOrientation β (R.compactCartanCorootGenerator γ) := by
  have ha := generator_pos ht hA (γ := β) (Finset.mem_insert_self _ _)
  have hb := generator_pos ht hB (γ := -β) (Finset.mem_insert_self _ _)
  rw [compactCartanCorootGenerator_neg ht, map_neg, Complex.neg_im, neg_pos] at hb
  have hn : R.compactCartanCorootGenerator β ≠ -R.compactCartanCorootGenerator β := by
    intro h
    have hh := ha
    rw [h, map_neg, Complex.neg_im, neg_pos] at hh
    exact ha.asymm hh
  unfold corootOrientation wallJump
  by_cases hp : R.compactCartanCorootGenerator γ = R.compactCartanCorootGenerator β
  · simp only [hp, ite_eq_right hn, ite_true, ite_eq_right ha.not_gt, ite_eq_left hb]
  by_cases hm : R.compactCartanCorootGenerator γ = -R.compactCartanCorootGenerator β
  · simp only [hm, map_neg, Complex.neg_im, neg_neg_iff_pos, ite_eq_left ha, ite_eq_right hb.not_gt,
      ite_true, ite_eq_right hn.symm]
  rw [ite_eq_right hm, ite_eq_right hp]
  rcases R.mem_or_neg_mem_of_isPositiveSystem ht hA hγ with h | h
  · have hs : γ ∈ S := (Finset.mem_insert.mp h).resolve_left (fun h => hp (by rw [h]))
    have he := generator_pos ht hB (γ := γ) (Finset.mem_insert_of_mem hs)
    rw [ite_eq_right (generator_pos ht hA h).not_gt, ite_eq_right he.not_gt]
  · have hs : -γ ∈ S := (Finset.mem_insert.mp h).resolve_left (by
      intro h
      apply hm
      rw [← h, compactCartanCorootGenerator_neg ht, neg_neg])
    have he := generator_pos ht hB (γ := -γ) (Finset.mem_insert_of_mem hs)
    have hf := generator_pos ht hA h
    rw [compactCartanCorootGenerator_neg ht, map_neg, Complex.neg_im, neg_pos] at he hf
    rw [ite_eq_left hf, ite_eq_left he, sub_self, sub_self]

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)


local notation "H" => R.cartanSliceSubalgebra h

open Langlands.Algebra
open scoped TensorProduct
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "ν(" a ")" => R.cartanSliceForm h (P.splitWallParameter hh a)

variable (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
  {Δ : Set ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}

local notation "J" => R.compactWeylGroup k
local notation "N" => P.inverseCayleyNormal (And.left hh)

include hα in
set_option maxHeartbeats 1800000 in
theorem exists_compactCoroot_normal (hI : R.IsInnerType) (hΔ : R.IsPositiveSystem k Δ) (j : J) :
    ∃ γ : k →ₗ[ℝ] ℂ, R.IsRoot k γ ∧
      discreteSeriesWeylInverse ht j N = R.compactCartanCorootGenerator γ := by
  obtain ⟨w, hw, _⟩ := P.existsUnique_wallWeylAction hh ht hΔ hI
    (P.splitWallParameter_regular_two_rho hh ht hΔ) j
  have hw' := (P.splitWallParameter_coroots hh ht).weyl
    (R.isSplitCartan_cartanSliceSubalgebra h hh.1) w⁻¹
  obtain ⟨γ,hγ,he⟩ := hw' _ _ (P.normalized_sliceCoroot hα)
  refine ⟨γ,hγ,imaginary_ext fun a ha => ?_⟩
  have he' : P.wallNormalExponent ν(a) w = (R.compactCartanCorootEvaluation γ a : ℂ) :=
    (he a).trans (R.compactCartanForm_corootElement ht hγ ha)
  change (discreteSeriesWeylRate ht a j N).im = _
  rw [IsWallWeylAction.normal P hh ht hw, wallNormalRate, he', Complex.ofReal_re,
    R.compactCartanCorootEvaluation_eq_im_generator]

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
  {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)} {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}

local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))

include hα in
set_option maxHeartbeats 1500000 in
theorem compactWallJumpSum_eq_oriented (hI : R.IsInnerType)
    (hA : R.IsPositiveSystem k Δ₁) (hB : R.IsPositiveSystem k Δ₂) (lam : k →ₗ[ℝ] ℂ) (y : k) :
    P.compactWallJumpSum hh ht Δ₁ Δ₂ lam y =
      ∑ j : J, discreteSeriesWeylDet ht j * (corootOrientation β (discreteSeriesWeylInverse ht j N) *
        Complex.exp (discreteSeriesWeylRate ht lam j y)) := by
  unfold compactWallJumpSum
  apply Finset.sum_congr rfl
  intro j _
  refine congrArg (discreteSeriesWeylDet ht j * ·)
    (congrArg (· * Complex.exp (discreteSeriesWeylRate ht lam j y)) ?_)
  change wallJump ((2 • rho Δ₁) (discreteSeriesWeylInverse ht j N)).im
    ((2 • rho Δ₂) (discreteSeriesWeylInverse ht j N)).im = _
  obtain ⟨γ,hγ,he⟩ := P.exists_compactCoroot_normal hh hα ht hI hA j
  rw [he]
  exact wallJump_eq_corootOrientation ht hA hB hγ

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
