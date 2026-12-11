import Langlands.Representation.RealReductive.UnitaryBlockOrbitalDistribution
import Langlands.Representation.RealReductive.UnitaryBlockPlaneWaves
import Langlands.Representation.RealReductive.UnitaryLieUniformTestSeminorm

/-! # Uniform bounds for the regular block orbital jets of localized plane waves -/

noncomputable section

open Function Langlands.Analysis Set TopologicalSpace
open scoped BigOperators Classical ContDiff Distributions Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℂ) (p : ι → ℕ)

local notation "B" => UnitaryBlockIndex a
local notation "k" b:max => unitaryDiagonalBlockRank a b
local notation "s" b:max => unitaryClusterSignature (a b.1) (p b.1) b.2
local notation "One" => (PUnit : Type)
local notation "A" b:max => ProductMatrices One (k b)
local notation "X" => UnitaryBlockAngles a
local notation "M" => UnitaryProductBlockMatrices a
local notation "e" => unitaryBlockSingletonAngleEquiv a

/-- Project block angles onto the singleton torus angles for one eigenvalue block. -/
def unitaryBlockSingletonAngleProjection (b : B) : X →L[ℝ] TorusAngles One (k b) :=
  (ContinuousLinearMap.proj b).comp (e).toContinuousLinearMap

private def factorWeightedWave {b : B} {K : Compacts (A b)}
    (χ : 𝓓_{K}(A b, ℂ)) (ξ : M →L[ℝ] ℝ) : TorusAngles One (k b) → ℂ :=
  unitaryWeightedLieOrbital (unitarySingletonTraceHaar (k b) (s b))
    (fixedSupportPlaneWaveTest (unitaryBlockRestrictCovector a b ξ) χ)

private theorem contDiffOn_factorWeightedWave {b : B} {K : Compacts (A b)}
    (χ : 𝓓_{K}(A b, ℂ)) (ξ : M →L[ℝ] ℝ) :
    ContDiffOn ℝ ∞ (factorWeightedWave a p χ ξ) unitaryLieRegularAngles := by
  intro y hy
  let F := fixedSupportPlaneWaveTest (unitaryBlockRestrictCovector a b ξ) χ
  exact (contDiffAt_unitaryWeightedLieOrbital _ F.contDiff F.hasCompactSupport hy).contDiffWithinAt

private theorem exists_projected_factorWave_bound {b : B} {K : Compacts (A b)}
    (χ : 𝓓_{K}(A b, ℂ)) (i : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (ξ : M →L[ℝ] ℝ) (x : X),
      e x b ∈ unitaryLieRegularAngles → ‖e x b‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i (factorWeightedWave a p χ ξ ∘ unitaryBlockSingletonAngleProjection a b) x‖ ≤
        C * (1 + ‖ξ‖) ^ m := by
  obtain ⟨m, C, hC, hbound⟩ := exists_uniform_unitaryWeightedLieOrbital_jet_bound
    (unitarySingletonTraceHaar (k b) (s b)) K (r := 1) zero_le_one i
  obtain ⟨D, hD, htest⟩ := exists_norm_iteratedFDeriv_fixedSupportPlaneWaveTest_le χ m
  obtain ⟨E, hE, hcov⟩ := norm_unitaryBlockRestrictCovector_le a b
  let L := unitaryBlockSingletonAngleProjection a b
  refine ⟨m, C * (D * (1 + E) ^ m) * ‖L‖ ^ i, by positivity, ?_⟩
  intro ξ x hx hx'
  let ξb := unitaryBlockRestrictCovector a b ξ
  have hscale : 1 + ‖ξb‖ ≤ (1 + E) * (1 + ‖ξ‖) := by
    have hξ := hcov ξ
    change ‖ξb‖ ≤ E * ‖ξ‖ at hξ
    nlinarith [norm_nonneg ξ]
  have hp := hbound (fixedSupportPlaneWaveTest ξb χ) (D * (1 + ‖ξb‖) ^ m)
    (by positivity) (fun l hl Y _ ↦ htest ξb l hl Y) (e x b) hx hx'
  change ‖iteratedFDeriv ℝ i (factorWeightedWave a p χ ξ) (L x)‖ ≤ _ at hp
  have hchain := L.iteratedFDerivWithin_comp_right (contDiffOn_factorWeightedWave a p χ ξ)
    isOpen_unitaryLieRegularAngles.uniqueDiffOn
    (isOpen_unitaryLieRegularAngles.preimage L.continuous).uniqueDiffOn
    (x := x) (show L x ∈ unitaryLieRegularAngles from hx) (i := i) (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ (isOpen_unitaryLieRegularAngles.preimage L.continuous) hx,
    iteratedFDerivWithin_of_isOpen _ isOpen_unitaryLieRegularAngles
      (show L x ∈ unitaryLieRegularAngles from hx)] at hchain
  calc
    _ ≤ ‖iteratedFDeriv ℝ i (factorWeightedWave a p χ ξ) (L x)‖ * ‖L‖ ^ i := by
      change ‖iteratedFDeriv ℝ i (factorWeightedWave a p χ ξ ∘ L) x‖ ≤ _
      rw [hchain]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ i (factorWeightedWave a p χ ξ) (L x)).norm_compContinuousLinearMap_le
          (fun _ ↦ L)
    _ ≤ C * (D * (((1 + E) * (1 + ‖ξ‖)) ^ m)) * ‖L‖ ^ i := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine hp.trans ?_
      gcongr
    _ = _ := by rw [mul_pow]; ring

private theorem exists_projected_factorWave_bounds {b : B} {K : Compacts (A b)}
    (χ : 𝓓_{K}(A b, ℂ)) (j : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (ξ : M →L[ℝ] ℝ) (x : X),
      e x b ∈ unitaryLieRegularAngles → ‖e x b‖ ≤ 1 → ∀ i ≤ j,
      ‖iteratedFDeriv ℝ i (factorWeightedWave a p χ ξ ∘ unitaryBlockSingletonAngleProjection a b) x‖ ≤
        C * (1 + ‖ξ‖) ^ m := by
  choose m C hC h using fun i : Fin (j + 1) ↦
    exists_projected_factorWave_bound a p χ (i : ℕ)
  refine ⟨∑ i, m i, ∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC i, ?_⟩
  intro ξ x hx hx' i hi
  let l : Fin (j + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  refine (h l ξ x hx hx').trans ?_
  gcongr
  · exact Finset.sum_nonneg fun t _ ↦ hC t
  · exact Finset.single_le_sum (fun t _ ↦ hC t) (Finset.mem_univ l)
  · exact le_add_of_nonneg_right (norm_nonneg ξ)
  · exact Finset.single_le_sum (fun t _ ↦ Nat.zero_le (m t)) (Finset.mem_univ l)

/-- Every fixed-order regular jet of a weighted block orbital integral
on a product-localized plane wave satisfies a uniform polynomial bound. -/
theorem exists_uniform_unitaryBlockProductPlaneWave_jet_bound {K : ∀ b : B, Compacts (A b)}
    (χ : ∀ b, 𝓓_{K b}(A b, ℂ)) (j : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (ξ : M →L[ℝ] ℝ) (x : X),
      unitaryBlockLinearVandermonde a x ≠ 0 → (∀ b, ‖e x b‖ ≤ 1) →
      ‖iteratedFDeriv ℝ j (unitaryBlockWeightedLieOrbital a p (unitaryBlockTraceHaar a p)
        (fixedSupportPlaneWaveTest ξ (unitaryBlockProductCutoff a χ))) x‖ ≤
        C * (1 + ‖ξ‖) ^ m := by
  choose m C hC h using fun b : B ↦ exists_projected_factorWave_bounds a p (χ b) j
  let coefficients : ℝ :=
    ∑ v ∈ (Finset.univ : Finset B).sym j, ((v : Multiset B).countPerms : ℝ)
  refine ⟨∑ b, m b, coefficients * ∏ b, C b,
    mul_nonneg (Finset.sum_nonneg fun v _ ↦ Nat.cast_nonneg _) (Finset.prod_nonneg fun b _ ↦ hC b),
    ?_⟩
  intro ξ x hx hball
  let Ω := {y : X | unitaryBlockLinearVandermonde a y ≠ 0}
  have hΩ : IsOpen Ω :=
    isOpen_ne_fun (contDiff_unitaryBlockLinearVandermonde a).continuous continuous_const
  have hxΩ : x ∈ Ω := hx
  let g (b : B) := factorWeightedWave a p (χ b) ξ ∘ unitaryBlockSingletonAngleProjection a b
  have hg (b : B) : ContDiffOn ℝ ∞ (g b) Ω :=
    ((contDiffOn_factorWeightedWave a p (χ b) ξ).comp_continuousLinearMap
      (unitaryBlockSingletonAngleProjection a b)).mono fun y hy ↦
        (unitaryBlockLinearVandermonde_ne_zero_iff a y).mp hy b
  have hprod :
      unitaryBlockWeightedLieOrbital a p (unitaryBlockTraceHaar a p)
        (fixedSupportPlaneWaveTest ξ (unitaryBlockProductCutoff a χ)) =
      fun z ↦ ∏ b, g b z := by
    rw [fixedSupportPlaneWaveTest_unitaryBlockProductCutoff]
    exact funext (unitaryBlockWeightedLieOrbital_prod_singleton a p _)
  rw [hprod]
  have hregular := (unitaryBlockLinearVandermonde_ne_zero_iff a x).mp hx
  have hproductBound := norm_iteratedFDerivWithin_prod_le
    (u := (Finset.univ : Finset B)) (fun b _ ↦ hg b) hΩ.uniqueDiffOn hxΩ (n := j) (by simp)
  simp_rw [iteratedFDerivWithin_of_isOpen _ hΩ hxΩ] at hproductBound
  calc
    _ ≤ ∑ v ∈ (Finset.univ : Finset B).sym j, ((v : Multiset B).countPerms : ℝ) *
          ∏ b, ‖iteratedFDeriv ℝ ((v : Multiset B).count b) (g b) x‖ := hproductBound
    _ ≤ ∑ v ∈ (Finset.univ : Finset B).sym j, ((v : Multiset B).countPerms : ℝ) *
          ∏ b, C b * (1 + ‖ξ‖) ^ m b := by
      gcongr with v hv b hb
      exact h b ξ x (hregular b) (hball b) _ ((Multiset.count_le_card b _).trans_eq v.card_coe)
    _ = _ := by
      rw [← Finset.sum_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      exact (mul_assoc coefficients _ _).symm

end Langlands.RealReductive
