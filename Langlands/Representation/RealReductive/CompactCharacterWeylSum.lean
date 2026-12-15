import Langlands.Representation.RealReductive.CayleyLeviTrace
import Langlands.Representation.RealReductive.CompactCartanCasimirValue
import Langlands.Representation.RealReductive.CompactCartanCharacterNonvanishingProof

/-! # Normalization of the compact Cartan formula on the identity component -/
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

variable {t : LieSubalgebra ℝ R.lieAlgebra}

open private symmetric_change from Langlands.Representation.RealReductive.CompactDirectionalPhase
open private symmetric_prod_rho from Langlands.Representation.RealReductive.CompactWallSymmetricDenominator

local notation "V" => (t →ₗ[ℝ] ℂ)
variable {S : Finset (t →ₗ[ℝ] ℂ)} (ht : R.IsCompactCartan t)
local notation "J" => R.compactWeylGroup t
local notation "q" => ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2)
local notation "D" => (fun y : t => schmidSymmetricDenominator S (fun γ => γ y))

/-- The signed normalized sum over Weyl representatives from the identity component. -/
def compactCharacterWeylSum (U : Finset V) (lam : V) (x : t) : ℂ :=
  (-1 : ℂ) ^ (q) * ∑ᶠ j : J, normalizedCompactCharacterTerm U lam (discreteSeriesWeylInverse ht j x)

set_option maxHeartbeats 1300000 in
theorem symmetricDenominator_compactWeyl (hs : R.IsPositiveSystem t (S : Set V)) (j : J) :
    ‖discreteSeriesWeylDet ht j‖ = 1 ∧ discreteSeriesWeylDet ht j * discreteSeriesWeylDet ht j = 1 ∧
    ∀ x : t, schmidSymmetricDenominator S (fun γ => γ (discreteSeriesWeylInverse ht j x)) =
      discreteSeriesWeylDet ht j * schmidSymmetricDenominator S (fun γ => γ x) := by
  have hS : R.IsCartanPositiveSystem t S := by
    obtain ⟨X,hX,e⟩ := hs
    rw [show S = R.compactCartanPositiveFinset ht X from Finset.coe_injective
      (e.trans (R.coe_compactCartanPositiveFinset ht X).symm)]
    exact R.isCartanPositiveSystem_compactCartanPositiveFinset ht hX
  let n := j.out
  let hg := R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht n
  let T := R.cartanRootTransport hg
  let ι : Subgroup.connectedComponentOfOne G → R.zeroGroup :=
    Subgroup.inclusion (R.connectedComponentOfOne_le_zeroGroup_of_isCompactCartan ht)
  have hc : Continuous ι := continuous_subtype_val.subtype_mk _
  let a : Subgroup.connectedComponentOfOne G := ⟨n, n.property.1⟩
  have ha : ι a ∈ Subgroup.connectedComponentOfOne R.zeroGroup := by
    let : ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
      isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    exact hc.mapsTo_connectedComponent 1 (show a ∈ connectedComponent 1 by simp)
  have hd : discreteSeriesWeylDet ht j = (-1 : ℂ) ^ (S.image T \ S).card :=
    R.det_adjoint_restrict_eq_neg_one_pow_of_mem_connectedComponentOfOne ht.isThetaStableCartan hS
      (ι a) ha ((compactCartanCharacterData R t ht).2.1 (n : G) n.property)
  rw [hd]
  refine ⟨by simp, by rw [← mul_pow]; simp, fun x => ?_⟩
  rw [← symmetric_change hS (R.isCartanPositiveSystem_image_transport hg hS)]
  unfold schmidSymmetricDenominator
  rw [Finset.prod_image (cartanRootTransport_injective hg).injOn]
  have he : discreteSeriesWeylInverse ht j x = cartanAdjointInv hg x := by
    apply Subtype.ext
    exact R.coe_cartanConjLieEquiv_symm hg x
  rw [he]
  rfl

include ht in
theorem normalizedCompactCharacterTerm_eq_symmetric (hs : R.IsPositiveSystem t (S : Set V))
    (lam : V) (x : t) : normalizedCompactCharacterTerm S lam x =
      Complex.exp (lam x) * (‖D x‖ : ℂ) / D x := by
  dsimp only
  rw [normalizedCompactCharacterTerm, symmetric_prod_rho, norm_mul, Complex.norm_exp,
    R.rho_re_eq_zero ht hs, Real.exp_zero, one_mul, norm_prod, Complex.ofReal_prod,
    Finset.prod_div_distrib, LinearMap.sub_apply, Complex.exp_sub]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem normalizedCompactCharacterTerm_weyl (hs : R.IsPositiveSystem t (S : Set V))
    (lam : V) (x : t) (j : J) :
    normalizedCompactCharacterTerm S lam (discreteSeriesWeylInverse ht j x) =
      (‖D x‖ : ℂ) / D x * (discreteSeriesWeylDet ht j *
        Complex.exp (discreteSeriesWeylRate ht lam j x)) := by
  obtain ⟨hn,hd,he⟩ := symmetricDenominator_compactWeyl ht hs j
  have hi : (discreteSeriesWeylDet ht j)⁻¹ = discreteSeriesWeylDet ht j :=
    inv_eq_of_mul_eq_one_right hd
  rw [normalizedCompactCharacterTerm_eq_symmetric ht hs]
  dsimp only
  rw [he, norm_mul, hn, one_mul,
    div_eq_mul_inv, mul_inv_rev, hi]
  change Complex.exp (discreteSeriesWeylRate ht lam j x) * _ * _ = _
  ring

include ht in
set_option maxHeartbeats 1800000 in
theorem compactCharacter_symmetric_numerator (h₀ : R.zeroGroup = ⊤)
    (hs : R.IsPositiveSystem t (S : Set V))
    {lam : V} {Θ : R.zeroGroup → ℂ} (hΘ : R.IsCompactCartanCharacterFormula t lam S Θ)
    (g : R.zeroGroup) (x : t) (hx : R.exp (x : R.lieAlgebra) = (g : G))
    (hr : R.IsRegular (g : G)) :
    ‖D x‖ = Real.sqrt |R.weylDiscriminant (g : G)| ∧
    D x * Θ g = (-1 : ℂ) ^ (q) * ∑ᶠ j : J, discreteSeriesWeylDet ht j *
      Complex.exp (discreteSeriesWeylRate ht lam j x) := by
  dsimp only
  obtain ⟨Y,hY,hpos⟩ := hs
  obtain ⟨B⟩ := R.nonempty_compactCartanSliceBasis t ht Y hY
  let b := (1 : R.cartanSubgroup t)
  have he : (g : G) = (b : G) * R.cartanSlice t x := by rw [← hx]; exact (one_mul _).symm
  have hden := B.symmetric_denominator ht hpos.symm b 0 R.exp_zero x
  rw [map_zero, Complex.exp_zero, one_mul, zero_add] at hden
  constructor
  · rw [← hden, norm_cartanSliceDenominator B.basis B.toWeightBasis ht.isThetaStableCartan
      h₀ (R.maximalCompact.one_mem), ← he]
  obtain ⟨ξ,d,ζ,-,hd,hζ,hf⟩ := hΘ
  have hc : (g : G) ∈ R.compactCartanSubgroup t := hx ▸ (compactCartanCharacterData R t ht).1 x
  let c : R.compactCartanSubgroup t := ⟨g,hc⟩
  have hchar := hf g hc hr
  change Θ g * (∏ᶠ α ∈ (S : Set V), (1 - (ζ α c : ℂ))) =
    _ * ∑ᶠ j : J, d j * (ξ j c : ℂ) at hchar
  rw [← hden, B.sliceDenominator_eq ht b x c he,
    B.prod_negativeFactors_eq ht c (fun α => (ζ α c : ℂ))
      (fun α hα => hζ α (hpos.symm ▸ hα) c), ← hpos, mul_assoc, mul_comm _ (Θ g), hchar,
    ← mul_assoc, mul_comm _ ((-1 : ℂ) ^ (q)), mul_assoc, mul_finsum]
  congr 1
  apply finsum_congr
  intro j
  let n := j.out
  have hn := (compactCartanCharacterData R t ht).2.1 (n : G) n.property
  have hi : ∀ Z ∈ t, R.adjoint (n : G)⁻¹ Z ∈ t :=
    (compactCartanCharacterData R t ht).2.1 _ (n⁻¹).property
  have h := hd n hn hi
  rw [show (QuotientGroup.mk n : J) = j from Quotient.out_eq' j,
    R.weylAct_eq_cartanConjForms hi (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht n)] at h
  have hdif : R.IsCharacterDifferential t (ξ j) (discreteSeriesWeylRate ht lam j - rho (S : Set V)) := h.1
  rw [show d j = discreteSeriesWeylDet ht j from h.2, hdif x c hx.symm, LinearMap.sub_apply,
    Complex.exp_sub]
  field_simp

theorem normalized_eq_compactCharacterWeylSum (h₀ : R.zeroGroup = ⊤)
    (hs : R.IsPositiveSystem t (S : Set V))
    {lam : V} {Θ : R.zeroGroup → ℂ} (hΘ : R.IsCompactCartanCharacterFormula t lam S Θ)
    (g : R.zeroGroup) (x : t) (hx : R.exp (x : R.lieAlgebra) = (g : G))
    (hr : R.IsRegular (g : G)) :
    (Real.sqrt |R.weylDiscriminant (g : G)| : ℂ) * Θ g = compactCharacterWeylSum ht S lam x := by
  obtain ⟨hn,he⟩ := compactCharacter_symmetric_numerator ht h₀ hs hΘ g x hx hr
  have hd : D x ≠ 0 := norm_ne_zero_iff.mp (hn.symm ▸
    Real.sqrt_ne_zero'.mpr (abs_pos.mpr hr))
  let : Finite J := R.finite_compactWeylGroup (compactCartanExponential R) ht
  let := Fintype.ofFinite J
  rw [← hn, compactCharacterWeylSum, finsum_eq_sum_of_fintype]
  simp_rw [normalizedCompactCharacterTerm_weyl ht hs, ← Finset.mul_sum]
  rw [mul_left_comm ((-1 : ℂ) ^ (q)), ← finsum_eq_sum_of_fintype, ← he]
  field_simp

end RealReductiveGroup
end Langlands.RealReductive
