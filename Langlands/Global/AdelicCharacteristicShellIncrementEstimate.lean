import Langlands.Global.AdelicCharacteristicRegularizedIncrement
import Langlands.Global.AdelicCharacteristicShellErrorIntegral
import Langlands.Global.AdelicTruncationSectorGeometry
import Langlands.Global.AdelicWavePacketChamberDecayReduction

/-! # Comparable characteristic increments from bounds on the proper shells -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅)) (T₀ : V fam.T)
  {n : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin n → ℝ))

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Proper" => {Q : Idx // Q ≠ fam.top}
local notation "QG" => NormOneRationalQuotient F G
local notation "dg" => normOneRationalQuotientHaarMeasure F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "power" => Fintype.card (fam.relativeSimpleRoots fam.bot)

/-- A pointwise exponential bound, after removing the square of the minimal half modulus,
for an integrable function on the proper shells gives an exponential characteristic increment.
Only comparable displacements in the given sector need satisfy the pointwise bounds. -/
def CharacteristicShellIncrementEstimateStatement : Prop :=
  C.compactSubgroup = K → IsRationalCovering C →
  ∀ (f : QG → ℂ), Measurable f → Integrable f dg → ∀ R₁ : ℝ,
    (∀ δ > (0 : ℝ), ∀ Q : Proper, ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
      ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
      fam.IsRegularTruncationParameter R₁ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
      ∀ x ∈ fam.characteristicShellPoints Q.val hK C T₀ (eT.symm t) (eT.symm s),
        ‖f (LeftCosetSpace.mk Γ x)‖ ≤ ‖fam.minimalShellHalfModulus hK x.val‖ ^ 2 *
          (B * Real.exp (-ε * ‖t‖))) →
    ∃ R > (0 : ℝ), R₁ ≤ R ∧ ∀ δ > (0 : ℝ), ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
      ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
      fam.IsRegularTruncationParameter R (eT.symm t) → ‖s‖ ≤ ‖t‖ →
      dist (∫ q in fam.truncationRegion hK C T₀ (eT.symm t), f q ∂dg)
        (∫ q in fam.truncationRegion hK C T₀ (eT.symm (t + s)), f q ∂dg) ≤ B * Real.exp (-ε * ‖t‖)

set_option maxHeartbeats 4000000 in
theorem characteristicShellIncrementEstimate : fam.CharacteristicShellIncrementEstimateStatement hK C T₀ eT := by
  classical
  intro hC hcov f hf hInt R₁ hB
  let : Finite Idx := (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).finite_subsets.to_subtype
  let : Fintype Proper := Fintype.ofFinite _
  obtain ⟨R₀, hR₀, hDiff⟩ := fam.characteristicRegularizedIncrement hK C hC hcov T₀
  let R := max R₀ R₁
  refine ⟨R, hR₀.trans_le (le_max_left _ _), le_max_right _ _, fun δ hδ => ?_⟩
  let P := fam.truncationSector eT δ
  let BShell (Q : Proper) (t s : Fin n → ℝ) :=
    fam.presentedCharacteristicShellIntegral hK C Q.val T₀ (eT.symm t) (eT.symm s) f
  have hShell (Q : Proper) : ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
      ∀ t ∈ P, ∀ s ∈ P, fam.IsRegularTruncationParameter R (eT.symm t) → ‖s‖ ≤ ‖t‖ →
        ‖BShell Q t s‖ ≤ B * Real.exp (-ε * ‖t‖) := by
    obtain ⟨A, ε, hA, hε, hPoint⟩ := hB δ hδ Q
    obtain ⟨T₁, B, hBpos, hIntegral⟩ :=
      fam.characteristicShellErrorIntegral_of_onPoints Q.val hK C eT hcov T₀
    obtain ⟨D, hD⟩ := ChamberDecay.exists_one_add_pow_mul_exp_neg_le (half_pos hε) power
    let c := 2 + ‖eT T₁‖
    let C₀ := B * c ^ power * A
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    refine ⟨C₀ * max D 0, ε / 2, by positivity, half_pos hε, fun t ht s hs hT hst => ?_⟩
    let π := LeftCosetSpace.projectionOfLE (fam.parabolicRationalNormOneSubgroup_le Q.val)
    have hT₁ : fam.IsRegularTruncationParameter R₁ (eT.symm t) :=
      ⟨hT.1, fun α hα => (le_max_right _ _).trans (hT.2 α hα)⟩
    have h := hIntegral (eT.symm t) (eT.symm s) (f ∘ π) (hf.comp (LeftCosetSpace.measurable_projectionOfLE _))
      (A * Real.exp (-ε * ‖t‖)) (by positivity) (fun x hx => by
        change ‖f (π (LeftCosetSpace.mk (parabolicRationalNormOneSubgroup (fam.p Q.val)) x))‖ ≤ _
        dsimp only [π]
        rw [LeftCosetSpace.projectionOfLE_mk]
        exact hPoint t ht s hs hT₁ hst x hx)
    have hsize : 1 + ‖eT (eT.symm t + eT.symm s - T₁)‖ ≤ c * (1 + ‖t‖) := by
      have hNorm : ‖t + s - eT T₁‖ ≤ ‖t‖ + ‖t‖ + ‖eT T₁‖ := by
        linarith [norm_sub_le (t + s) (eT T₁), norm_add_le t s]
      have hChart : eT (eT.symm t + eT.symm s - T₁) = t + s - eT T₁ := by
        change eT.toLinearMap (eT.symm t + eT.symm s - T₁) = _
        rw [map_sub, map_add]
        change eT (eT.symm t) + eT (eT.symm s) - eT T₁ = _
        rw [eT.apply_symm_apply, eT.apply_symm_apply]
      rw [hChart]
      dsimp only [c]
      nlinarith [norm_nonneg (eT T₁), mul_nonneg (norm_nonneg t) (norm_nonneg (eT T₁))]
    have hExp : Real.exp (-ε * ‖t‖) = Real.exp (-(ε / 2) * ‖t‖) * Real.exp (-(ε / 2) * ‖t‖) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ B * (1 + ‖eT (eT.symm t + eT.symm s - T₁)‖) ^ power *
          (A * Real.exp (-ε * ‖t‖)) := h.2
      _ ≤ B * (c * (1 + ‖t‖)) ^ power * (A * Real.exp (-ε * ‖t‖)) := by gcongr
      _ = C₀ * ((1 + ‖t‖) ^ power * Real.exp (-(ε / 2) * ‖t‖)) * Real.exp (-(ε / 2) * ‖t‖) := by
        rw [mul_pow, hExp]
        dsimp only [C₀]
        ring
      _ ≤ C₀ * max D 0 * Real.exp (-(ε / 2) * ‖t‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by simpa only [neg_mul] using (hD ‖t‖ (norm_nonneg _)).trans (le_max_left D 0))
          hC₀) (Real.exp_nonneg _)
  choose B eps hB₀ heps hBnd using hShell
  let s₀ : Finset ℝ := insert 1 (Finset.univ.image eps)
  have hs₀ : s₀.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε := s₀.min' hs₀
  have hε : 0 < ε := by
    change 0 < s₀.min' hs₀
    rcases Finset.mem_insert.mp (Finset.min'_mem s₀ hs₀) with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨Q, _, hq⟩ := Finset.mem_image.mp h
      rw [← hq]
      exact heps Q
  have hεle (Q : Proper) : ε ≤ eps Q :=
    Finset.min'_le s₀ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ Q)))
  refine ⟨∑ Q : Proper, B Q, ε, Finset.sum_nonneg fun _ _ => hB₀ _, hε, fun t ht s hs hT hst => ?_⟩
  let v (Q : Idx) := UnitaryPairingExpansion.zero fam Q
  have hReg (Q : Idx) : (v Q).IsRegular := by
    intro lam hlam
    exact (Finset.notMem_empty lam hlam).elim
  have hCut (α : characterLattice fam.T) (hα : α ∈ simpleRelativeRoots fam.i fam.ν) :
      R₀ ≤ eval fam.T α (eT.symm t) := (le_max_left _ _).trans (hT.2 α hα)
  have hSd (α : characterLattice fam.T) (hα : α ∈ simpleRelativeRoots fam.i fam.ν) :
      0 ≤ eval fam.T α (eT.symm s) := (mul_nonneg hδ.le (norm_nonneg s)).trans (hs.2 α hα)
  have hExact := (hDiff (eT.symm t) (eT.symm s) hCut ht.1 hs.1 hSd f hInt.integrableOn
    (fun _ => 0) v hReg).2
  have hZero (T : V fam.T) : fam.regularizedPairing (fun _ => 0) v T = 0 := by
    simp [regularizedPairing]
  dsimp only at hExact
  simp only [hZero, sub_zero, Complex.ofReal_zero, zero_mul, finsum_zero, ← map_add] at hExact
  rw [dist_comm, dist_eq_norm, hExact, finsum_eq_sum_of_fintype]
  calc
    _ ≤ ∑ Q : Proper, ‖BShell Q t s‖ := norm_sum_le _ _
    _ ≤ ∑ Q : Proper, B Q * Real.exp (-ε * ‖t‖) := Finset.sum_le_sum fun Q _ =>
      (hBnd Q t ht s hs hT hst).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hεle Q)) (norm_nonneg _))) (hB₀ Q))
    _ = _ := (Finset.sum_mul ..).symm

end Langlands.Global.StandardParabolicFamily
