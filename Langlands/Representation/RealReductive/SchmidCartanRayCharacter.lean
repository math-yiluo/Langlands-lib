import Langlands.Representation.RealReductive.SchmidCartanGroupMatching
import Langlands.Representation.RealReductive.RealCartanRankOneRayDenominator
import Langlands.Representation.RealReductive.CartanLengthProduct
import Langlands.Representation.RealReductive.PolynomialSphericalWeight
import Langlands.Representation.RealReductive.CompactCartanSliceData

/-! # The Schmid numerator from denominator-weighted character formulas -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive

variable {W : Type*} [Fintype W]

open private cartanLength_exp_smul_of_nonneg from
  Langlands.Representation.RealReductive.PolynomialSphericalWeight

section Multiplier
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def rayFactor (M : Y × ℝ → ℂ) (c : ℂ) (s : ℝ) (p : Y × ℝ) : ℂ :=
  M (p.1, s * p.2 ^ 2) / c

private theorem smooth_rayFactor {M : Y × ℝ → ℂ} (hM : ContDiff ℝ ∞ M) (c : ℂ) (s : ℝ) :
    ContDiff ℝ ∞ (rayFactor M c s) := by
  exact (hM.comp (contDiff_fst.prodMk (contDiff_const.mul (contDiff_snd.pow 2)))).div_const c

private theorem derivative_rayFactor {M : Y × ℝ → ℂ} (hM : ContDiff ℝ ∞ M)
    (c : ℂ) (s : ℝ) (z : Y) : rankOneWallDerivative (rayFactor M c s) z = 0 := by
  have hq : HasDerivAt (fun t : ℝ => s * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul s
  have hm : HasDerivAt (fun t : ℝ => M (z,s * t ^ 2)) 0 0 := by
    simpa [show ((0 : Y), (0 : ℝ)) = 0 by rfl] using! ((hM.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const _ z).prodMk hq))
  exact (hm.div_const c).deriv.trans (zero_div c)

end Multiplier

namespace RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "𝓘R" => 𝓘(ℝ, R.lieAlgebra)
local notation "HC" => IsHarishChandraClass (G := G) 𝓘R
local notation "IsSplit(" a ")" => IsCompl (LinearMap.range (conjugationDifference 𝓘R a))
  (LinearMap.ker (conjugationDifference 𝓘R a))
variable [T2Space G]
namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α
local notation "a₀" => (b : G)

/-- The denominator times the character has the indicated numerator locally
on the positive ray. -/
def HasRayCharacterFormula (b : R.cartanSubgroup h) (X : R.lieAlgebra)
    (θ : G → ℂ) (A F : Z × ℝ → ℂ) : Prop :=
  ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 → A p * θ (rankOneRayPoint b X p) = F p

omit [T2Space G] in
include hh in
private theorem splitRay_length (b : R.cartanSubgroup h) (z : Z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t →
      1 + R.cartanLength (rankOneRayPoint b P.coroot (z,t)) ≤ B * t := by
  let g := (b : G) * R.cartanSlice h z.val
  let H : R.pSpace := ⟨P.coroot, R.mem_pSpace.mpr (congrArg Subtype.val P.daggerLie_coroot)⟩
  obtain ⟨L,hL,hprod⟩ := R.exists_cartanLength_mul_le
  have hg := R.cartanLength_nonneg g
  have he := R.cartanLength_nonneg (R.exp (H : R.lieAlgebra))
  refine ⟨1 + L * (R.cartanLength g + R.cartanLength (R.exp (H : R.lieAlgebra))),
    by positivity, fun t ht => ?_⟩
  have heq : rankOneRayPoint b P.coroot (z,t) = g * R.exp (t • (H : R.lieAlgebra)) := by
    change (b : G) * R.cartanSlice _ (z.val + t • P.coroot) = _
    rw [R.cartanSlice_add _ hh.1, ← mul_assoc]
    rfl
  rw [heq]
  refine (add_le_add_right (hprod _ _) _).trans ?_
  rw [cartanLength_exp_smul_of_nonneg H (zero_le_one.trans ht)]
  nlinarith [mul_nonneg (mul_nonneg hL.le hg) (sub_nonneg.mpr ht)]

omit [T2Space G] in
include hh in
theorem splitRay_polynomialGrowth {A : Z × ℝ → ℂ}
    (hA : IsRankOneRayDenominator b P.coroot A) {θ : G → ℂ}
    {C d : ℝ} (hC : 0 ≤ C) (hbound : ∀ g, R.IsRegular g →
      Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ C * (1 + R.cartanLength g) ^ d)
    (z : Z) : ∃ (K : ℝ) (k : ℕ), ∀ᶠ t : ℝ in atTop,
      ‖A (z,t) * θ (rankOneRayPoint b P.coroot (z,t))‖ ≤ K * t ^ k := by
  obtain ⟨_,a,_,he⟩ := hA
  obtain ⟨B,hB,h⟩ := P.splitRay_length hh b z
  obtain ⟨k,hk⟩ := exists_nat_gt d
  refine ⟨Real.sqrt ‖a‖ * C * B ^ k,k,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  let g := rankOneRayPoint b P.coroot (z,t)
  have hn : ‖A (z,t)‖ = Real.sqrt ‖a‖ * Real.sqrt |R.weylDiscriminant g| := by
    rw [← Real.sqrt_mul (norm_nonneg _), ← Real.norm_eq_abs, ← Complex.norm_real,
      ← norm_mul, ← he, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_mul, hn, mul_assoc]
  have hg := R.cartanLength_nonneg g
  have h₁ : Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ C * (1 + R.cartanLength g) ^ d := by
    by_cases hr : R.IsRegular g
    · exact hbound g hr
    · have hzero : R.weylDiscriminant g = 0 := not_ne_iff.mp hr
      rw [hzero,abs_zero,Real.sqrt_zero,zero_mul]
      positivity
  have h₂ : (1 + R.cartanLength g) ^ d ≤ (B*t)^k := by
    refine (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hg) hk.le).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (h t ht) _
  refine (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ hC))
    (Real.sqrt_nonneg ‖a‖)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

private theorem ray_mul_cancel {x a m d t r : ℂ} (hd : d ≠ 0)
    (he : m * a = t * d) (hf : a * x = r) : t * x = m / d * r := by
  rw [← hf, div_mul_eq_mul_div, ← mul_assoc, he]
  field_simp

private theorem compact_ray_mul_cancel {x a m d c t r u : ℂ} (hd : d ≠ 0) (hc : c ≠ 0)
    (he : m * a = t * c) (hf : a * x = u * r) :
    t * x = m / d * (u * d / c * r) := by
  rw [ray_mul_cancel hc he hf]
  field_simp

omit [T2Space G] in
private theorem scale_raySum (rate : W → ℝ) (weight : W → Z →ₗ[ℝ] ℂ)
    (weyl : Finset W) (sign : W → ℂ) (u k : ℂ) (p : Z × ℝ) :
    schmidCartanRaySum rate weight (fun w => if w ∈ weyl then k * sign w else 0) u p =
      k * schmidCartanRaySum rate weight (fun w => if w ∈ weyl then sign w else 0) u p := by
  simp only [schmidCartanRaySum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

omit [T2Space G] in
include hh hα hb in
set_option maxHeartbeats 1600000 in
private theorem rayNumerators_of_denominator (hR : R.IsConnectedRealPoints)
    {θ : G → ℂ} {A B : Z × ℝ → ℂ} (hA : IsRankOneRayDenominator b P.coroot A)
    (hB : IsRankOneRayDenominator b P.compactDirection B)
    (hz : ∀ z, A (z,0) = 0) (hd : rankOneWallDerivative A 0 ≠ 0)
    (rate : W → ℝ) (weight : W → Z →ₗ[ℝ] ℂ) (coeff : W → ℂ)
    (weyl : Finset W) (sign : W → ℂ) (u : ℂ)
    (h₁ : HasRayCharacterFormula b P.coroot θ A (schmidCartanRaySum rate weight coeff 1))
    (h₂ : HasRayCharacterFormula b P.compactDirection θ B
      (fun p => u * schmidCartanRaySum rate weight (fun w => if w ∈ weyl then sign w else 0) u p)) :
    ∃ M : Z × ℝ → ℂ, ContDiff ℝ ∞ M ∧ M 0 = 1 ∧
      P.HasCartanRayNumerators b θ
        (rayFactor M (rankOneWallDerivative A 0) 1 * schmidCartanRaySum rate weight coeff 1)
        (rayFactor M (rankOneWallDerivative A 0) (-1) * schmidCartanRaySum rate weight
          (fun w => if w ∈ weyl then
            u * rankOneWallDerivative A 0 / rankOneWallDerivative B 0 * sign w else 0) u) := by
  obtain ⟨hb₀,M,hM,hM₀,he⟩ := P.exists_rankOneRayMultiplier hh hα hb hR hA hB hz hd
  refine ⟨M,hM,hM₀,?_⟩
  let r (p : Z × ℝ) := (p.1, Real.sqrt |p.2|)
  have hr : Tendsto r (𝓝 0) (𝓝 0) := by
    have hr' : Continuous r := continuous_fst.prodMk continuous_snd.abs.sqrt
    simpa [r] using! hr'.tendsto 0
  unfold HasRayCharacterFormula at h₁ h₂
  unfold HasCartanRayNumerators
  filter_upwards [hr.eventually he,hr.eventually h₁, hr.eventually h₂] with p hp hs hc hq
  have ht := Real.sqrt_pos.mpr (abs_pos.mpr hq)
  obtain ⟨ha,hb'⟩ := hp ht.ne'
  rw [Complex.real_smul]
  by_cases h : 0 < p.2
  · simp only [rankOneNormalVector, h, ite_true, Pi.mul_apply, rayFactor, one_mul]
    exact ray_mul_cancel hd ha (hs ht)
  · simp only [rankOneNormalVector, h, ite_false, Pi.mul_apply, rayFactor, neg_one_mul]
    rw [scale_raySum rate weight weyl sign u
      (u * rankOneWallDerivative A 0 / rankOneWallDerivative B 0)]
    exact compact_ray_mul_cancel hd hb₀ hb' (hc ht)

set_option maxHeartbeats 2200000 in
include hh hα hb in
/-- The two ordinary ray character formulas, the Casimir equation and a
polynomial bound for the discriminant-weighted character determine the
split sum with its relative leading-derivative normalization. -/
theorem schmidSplitCartanExpansion_eq_numerator_of_rayCharacter
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hc : HC) (ha : IsSplit(a₀)) (μ : Measure G) [μ.IsHaarMeasure]
    {D : ManifoldTestFunction 𝓘R G →ₗ[ℂ] ℂ} {ev : ℂ}
    (hD : IsHarishChandraCasimirEigenDistribution 𝓘R hc D ev)
    {θ : G → ℂ} (hθ : IsSmoothHaarRepresentativeOn 𝓘R μ D {g | IsHarishChandraRegular 𝓘R g} θ)
    (hclass : ∀ x y, IsConj x y → θ x = θ y)
    (rate : W → ℝ) (weight : W → Z →ₗ[ℝ] ℂ)
    {E : Type*} (weyl : Finset W) (positive : Finset E) (root : W → E) (sign : W → ℂ)
    (s : Equiv.Perm W) (hs : Function.Involutive s) (coeff : W → ℂ)
    (hsrate : ∀ w, rate (s w) = -rate w) (hregular : ∀ w, rate w ≠ 0)
    (hside : ∀ w ∈ weyl, root w ∈ positive ↔ rate w < 0)
    (hpair : ∀ j k, weight k = weight j ↔ k = j ∨ k = s j)
    (hR : R.IsConnectedRealPoints) {u : ℂ} (hu : u ≠ 0)
    {A B : Z × ℝ → ℂ} (hA : IsRankOneRayDenominator b P.coroot A)
    (hB : IsRankOneRayDenominator b P.compactDirection B)
    (hz : ∀ z, A (z,0) = 0) (hd : rankOneWallDerivative A 0 ≠ 0)
    (h₁ : HasRayCharacterFormula b P.coroot θ A (schmidCartanRaySum rate weight coeff 1))
    (h₂ : HasRayCharacterFormula b P.compactDirection θ B
      (fun p => u * schmidCartanRaySum rate weight (fun w => if w ∈ weyl then sign w else 0) u p))
    (hfar : ∀ᶠ z in 𝓝 (0 : Z), ∀ᶠ t : ℝ in atTop,
      A (z,t) * θ (rankOneRayPoint b P.coroot (z,t)) = schmidCartanRaySum rate weight coeff 1 (z,t))
    {C d : ℝ} (hC : 0 ≤ C) (hbound : ∀ g, R.IsRegular g →
      Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ C * (1 + R.cartanLength g) ^ d)
    (x : Z) (t : ℝ) :
    schmidSplitCartanExpansion rate (fun w y => weight w y) coeff x t =
      (u * rankOneWallDerivative A 0 / rankOneWallDerivative B 0) *
        schmidSplitCartanNumerator weyl positive root sign
          (fun w => weight w x + (rate w * t : ℝ))
          (fun w => weight (s w) x + (rate (s w) * t : ℝ)) := by
  obtain ⟨M,hM,hM₀,hr⟩ := P.rayNumerators_of_denominator hh hα hb hR hA hB hz hd rate weight
    coeff weyl sign u h₁ h₂
  let a := rankOneWallDerivative A 0
  let k := u * a / rankOneWallDerivative B 0
  have hw : ∀ᶠ z in 𝓝 (0 : Z), rayFactor M a 1 (z,0) ≠ 0 ∧
      rayFactor M a 1 (z,0) = rayFactor M a (-1) (z,0) ∧
      rankOneWallDerivative (rayFactor M a 1) z = 0 ∧ rankOneWallDerivative (rayFactor M a (-1)) z = 0 := by
    have hn : ∀ᶠ z in 𝓝 (0 : Z), M (z,0) ≠ 0 :=
      (hM.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
        (isOpen_ne.mem_nhds (show M 0 ≠ 0 by rw [hM₀]; exact one_ne_zero))
    filter_upwards [hn] with z hne
    refine ⟨?_, ?_, derivative_rayFactor hM _ _ z, derivative_rayFactor hM _ _ z⟩
    · simpa [rayFactor] using div_ne_zero hne hd
    · simp [rayFactor]
  have hg : ∀ᶠ z in 𝓝 (0 : Z), ∃ (L : ℝ) (n : ℕ), ∀ᶠ r : ℝ in atTop,
      ‖schmidSplitCartanExpansion rate (fun w y => weight w y) coeff z r‖ ≤ L * r ^ n := by
    filter_upwards [hfar] with z hz'
    obtain ⟨L,n,hg⟩ := P.splitRay_polynomialGrowth hh hA hC hbound z
    refine ⟨L,n,?_⟩
    filter_upwards [hz',hg] with r he hle
    rw [he] at hle
    simpa [schmidCartanRaySum,schmidSplitCartanExpansion] using hle
  rw [P.schmidSplitCartanExpansion_eq_numerator_of_casimir hh hα hb hc ha μ hD hθ hclass rate weight
    weyl positive root (fun w => k * sign w) s hs coeff hsrate hregular hside hpair hu
    (smooth_rayFactor hM a 1) (smooth_rayFactor hM a (-1)) hw hr hg x t]
  simp only [schmidSplitCartanNumerator, Finset.mul_sum, mul_assoc, k, a]

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
