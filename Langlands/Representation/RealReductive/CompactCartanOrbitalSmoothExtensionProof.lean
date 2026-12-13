import Langlands.Representation.RealReductive.InnerOrbitalExtension
import Langlands.Representation.RealReductive.CompactCartanOrbitalSmoothExtensionStatement
import Langlands.Representation.RealReductive.EllipticRhoCoverExpansion
import Langlands.Representation.RealReductive.EllipticRhoDenominatorSmooth
import Langlands.Representation.RealReductive.CompactCartanDominantParameter
import Langlands.Representation.RealReductive.EllipticCartanRootCharacter
import Langlands.Analysis.Local.QuotientNormalizingFunction

/-! # Smooth extension of the compact Cartan orbital integral in exponential coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup
open scoped ContDiff ENNReal

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
    {P : Finset (𝔱 →ₗ[ℝ] ℂ)}

namespace CompactCartanOrbital

private theorem surj (ht : R.IsCompactCartan 𝔱) : Function.Surjective (R.cartanZeroToCartan 𝔱) :=
  fun _ => exists_cartanZeroToCartan_eq (fun _ =>
    R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
      (R.lieSplitComponent_eq_bot_of_isCompactCartan ht) (R.exp_mem_connectedComponent_one _))

private theorem root_exp (ht : R.IsCompactCartan 𝔱) {α : 𝔱 →ₗ[ℝ] ℂ}
    (ha : R.IsCartanRoot 𝔱 α) (X : 𝔱) (b : R.cartanSubgroup 𝔱)
    (hb : ((b : R.zeroGroup) : G) = R.exp X) :
    (R.cartanRootCharacter 𝔱 α b : ℂ) = Complex.exp (α X) := by
  obtain ⟨Y, hY⟩ := surj ht X
  have he : (b : R.zeroGroup) = R.cartanZeroExp 𝔱 Y := by
    apply Subtype.ext
    rw [hb, coe_cartanZeroExp, hY]
  rw [cartanRootCharacter_cartanZeroExp_of_finrank_one
    (R.finrank_cartanRootSpace_eq_one ht.isThetaStableCartan ha) Y b he, hY]

private theorem exists_lift (ht : R.IsCompactCartan 𝔱) (hP : R.IsCartanPositiveSystem 𝔱 P)
    (X : 𝔱) : ∃ x : R.rhoCover 𝔱 P, ((x.val.1 : R.zeroGroup) : G) = R.exp X ∧
      (x.val.2 : ℂ) = Complex.exp (R.rhoFunctional 𝔱 P X) := by
  obtain ⟨Y, hY⟩ := surj ht X
  let b : R.cartanSubgroup 𝔱 := ⟨_, cartanZeroExp_mem_cartanSubgroup ht.1 Y⟩
  have hb : ((b : R.zeroGroup) : G) = R.exp X := (coe_cartanZeroExp Y).trans (by rw [hY])
  refine ⟨⟨(b, Units.mk0 _ (Complex.exp_ne_zero (R.rhoFunctional 𝔱 P X))), ?_⟩, hb, rfl⟩
  apply (R.mem_rhoCover 𝔱).mpr
  apply Units.ext
  change Complex.exp (R.rhoFunctional 𝔱 P X) ^ 2 = (R.rhoSquareCharacter 𝔱 P b : ℂ)
  rw [rhoSquareCharacter, MonoidHom.finsetProd_apply, Units.coe_prod,
    Finset.prod_congr rfl fun α ha => root_exp ht (hP.isCartanRoot ha) X b hb,
    ← Complex.exp_sum, pow_two, ← Complex.exp_add]
  congr 1
  simp only [rhoFunctional, LinearMap.smul_apply, LinearMap.sum_apply, Complex.real_smul]
  push_cast
  ring

private theorem smooth_lift (ht : R.IsCompactCartan 𝔱)
    (F : R.rhoCover 𝔱 P → ℂ) (hF : R.IsRhoCoverSmoothOn 𝔱 P Set.univ F)
    (e : 𝔱 → R.rhoCover 𝔱 P)
    (he : ∀ X, (((e X).val.1 : R.zeroGroup) : G) = R.exp X ∧
      ((e X).val.2 : ℂ) = Complex.exp (R.rhoFunctional 𝔱 P X)) :
    ContDiff ℝ ∞ (fun X => F (e X)) := by
  obtain ⟨s, hs⟩ := (R.cartanZeroToCartan 𝔱).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (surj ht))
  have hs' (Z : 𝔱) : R.cartanZeroToCartan 𝔱 (s Z) = Z := LinearMap.congr_fun hs Z
  apply contDiff_iff_contDiffAt.mpr
  intro X
  let g (Z : 𝔱) := s (Z - X)
  have hg : ContDiff ℝ ∞ g := s.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have h := hF (e X) (Set.mem_univ _)
  rw [show (0 : R.cartanZeroLieAlgebra 𝔱) = g X by simp [g]] at h
  refine (h.comp X hg.contDiffAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z => ?_)
  symm
  apply rhoCoverExtend_eq F (e Z)
  apply Prod.ext
  · apply Subtype.ext
    change (((e Z).val.1 : R.zeroGroup) : G) =
      (((e X).val.1 : R.zeroGroup) : G) * (R.cartanZeroExp 𝔱 (s (Z - X)) : G)
    rw [(he Z).1, (he X).1, coe_cartanZeroExp, hs',
      ← R.exp_add_of_commute (R.commute_of_mem_cartan ht.1 X.property (Z - X).property)]
    exact congrArg R.exp (congrArg (fun t : 𝔱 => (t : R.lieAlgebra)) (add_sub_cancel X Z).symm)
  · change ((e Z).val.2 : ℂ) = ((e X).val.2 : ℂ) *
      Complex.exp (R.rhoFunctional 𝔱 P (R.cartanZeroToCartan 𝔱 (s (Z - X))))
    rw [(he Z).2, (he X).2, hs', ← Complex.exp_add, ← map_add, add_sub_cancel]

private theorem orbital_eq {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {τ : Measure (R.cartanSubgroup 𝔱)} [τ.IsHaarMeasure] [τ.IsMulRightInvariant]
    [IsProbabilityMeasure τ] {ν : Measure (LeftQuotient (R.cartanSubgroup 𝔱))}
    (hν : IsCompatible (R.cartanSubgroup 𝔱) μ τ ν)
    (f : R.zeroGroup → ℂ) (hf : Continuous f) (X : 𝔱) (b : R.zeroGroup)
    (hb : (b : G) = R.exp X) :
    cartanOrbitalIntegral 𝔱 ν b f = ∫ x, f (x⁻¹ * b * x) ∂μ := by
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have hc : R.cartanSubgroup 𝔱 ≤ Subgroup.centralizer {b} := by
    intro t ht
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Subtype.ext
    change (t : G) * (b : G) = (b : G) * (t : G)
    rw [hb, ← mul_inv_eq_iff_eq_mul, ← R.exp_adjoint_eq, R.mem_cartanSubgroup.mp ht X X.property]
  have hnorm : IsNormalizingFunction (R.cartanSubgroup 𝔱) τ (fun _ => 1) :=
    ⟨measurable_const, by simp⟩
  have hm : Measurable (fun x => f (x⁻¹ * b * x)) :=
    (hf.comp ((continuous_inv.mul_const b).mul continuous_id)).measurable
  unfold cartanOrbitalIntegral centralizingOrbitFunction
  rw [dite_eq_left hc, hν.integral_descend_eq (R.isClosed_cartanSubgroup 𝔱) hnorm _ hm]
  simp

private theorem denominator_eq (ht : R.IsCompactCartan 𝔱) (hP : R.IsCartanPositiveSystem 𝔱 P)
    (X : 𝔱) (x : R.rhoCover 𝔱 P) (hb : ((x.val.1 : R.zeroGroup) : G) = R.exp X)
    (hz : (x.val.2 : ℂ) = Complex.exp (R.rhoFunctional 𝔱 P X)) :
    R.weylDenominator 𝔱 P x = Complex.exp (rho (P : Set _) X) *
      (∏ᶠ α ∈ (P : Set (𝔱 →ₗ[ℝ] ℂ)), (1 - Complex.exp (-(α X)))) := by
  have hr : R.rhoFunctional 𝔱 P X = rho (P : Set _) X := by
    simp only [rho, rhoFunctional, finsum_mem_coe_finset, LinearMap.smul_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast
    rfl
  rw [weylDenominator, hz, hr, finprod_mem_coe_finset]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun α ha => ?_)
  rw [Units.val_inv_eq_inv_val, root_exp ht (hP.isCartanRoot ha) X _ hb, Complex.exp_neg]

end CompactCartanOrbital

open CompactCartanOrbital

/-- Smooth extension on the entire compact Cartan algebra. -/
theorem compactCartanOrbitalSmoothExtension (R : RealReductiveGroup A G) :
    CompactCartanOrbitalSmoothExtensionStatement R := by
  intro hI hG 𝔱 ht Δ hΔ m hm
  have heq : m = borel R.zeroGroup := hm.measurable_eq
  subst m
  intro μ hμ d f hf hvan
  obtain ⟨Z,hZ,rfl⟩ := hΔ
  let P := R.compactCartanPositiveFinset ht Z
  have hP : R.IsCartanPositiveSystem 𝔱 P := R.isCartanPositiveSystem_compactCartanPositiveFinset ht hZ
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar hI μ
  have : CompactSpace (R.cartanSubgroup 𝔱) := R.compactSpace_cartanSubgroup_of_isEllipticCartan hI
    ht.isEllipticCartan
  have : SecondCountableTopology (R.cartanSubgroup 𝔱) := TopologicalSpace.Subtype.secondCountableTopology _
  let τ : Measure (R.cartanSubgroup 𝔱) := haarMeasure ⊤
  have : τ.IsHaarMeasure := isHaarMeasure_haarMeasure _
  have : IsProbabilityMeasure τ := ⟨Measure.haarMeasure_self⟩
  have : IsMulRightInvariant τ := Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace τ
  obtain ⟨ν,hν⟩ := compatibleMeasureExists _ (R.isClosed_cartanSubgroup 𝔱) μ τ
  obtain ⟨F,hF,hreg,-⟩ := InnerOrbital.extension A G R hI hG 𝔱 ht.isThetaStableCartan P hP d μ τ ν hν
    (fun x => f (x : G)) hf (fun 𝔥 hh hr => hvan 𝔥 hh (Nat.zero_le _ |>.trans_lt hr) μ)
  choose e he using exists_lift ht hP
  refine ⟨_, smooth_lift ht F hF e he, ?_⟩
  rw [← R.coe_compactCartanPositiveFinset ht Z]
  intro X hX
  obtain ⟨hb,hz⟩ := he X
  have hx : e X ∈ R.rhoCoverRegularSet 𝔱 P := by
    intro α hα
    exact R.cartanRootCharacter_ne_one_at_regular ht.isThetaStableCartan
      (hP.isCartanRoot hα) _ (hb.symm ▸ hX)
  change F (e X) = _
  rw [hreg _ hx, invariantIntegral, realRootSign_eq_one_of_isEllipticCartan ht.isEllipticCartan,
    Complex.ofReal_one, one_mul, denominator_eq ht hP X (e X) hb hz,
    orbital_eq hν _ (continuous_of_isSmoothOnZeroGroup hI hf.1) X _ hb]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, hb, P]

end Langlands.RealReductive
