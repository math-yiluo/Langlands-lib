import Langlands.Global.AdelicCharacteristicShellErrorIntegral
import Langlands.Global.AdelicWavePacketChamberDecayReduction

/-! # Exponential bounds for the integrated characteristic shell remainder -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors ArthurTruncation

private theorem norm_pairing_sub_le {u v u₀ v₀ : ℂ} {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hDB : D ≤ B) (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) (hu₀ : ‖u - u₀‖ ≤ D) (hv₀ : ‖v - v₀‖ ≤ D) :
    ‖u * star v - u₀ * star v₀‖ ≤ 3 * B * D := by
  have hForm : u * star v - u₀ * star v₀ = u * star (v - v₀) + (u - u₀) * star v₀ := by
    rw [star_sub]
    ring
  have hv₀Bound : ‖v₀‖ ≤ 2 * B := by
    calc
      ‖v₀‖ = ‖v - (v - v₀)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖v‖ + ‖v - v₀‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add hv (hv₀.trans hDB)
      _ = _ := by ring
  rw [hForm]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  calc
    _ ≤ B * D + D * (2 * B) := add_le_add
      (mul_le_mul hu hv₀ (norm_nonneg _) hB)
      (mul_le_mul hu₀ hv₀Bound (norm_nonneg _) hD)
    _ = _ := by ring

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅))

local notation "T" => fam.T
local notation "Γ" => parabolicRationalNormOneSubgroup (F := F) (fam.p Q)
local notation "Y" => LeftCosetSpace (Γ)
local notation "dQ" => LeftCosetSpace.haarQuotientMeasure (Γ)
  (isDiscrete_parabolicRationalNormOneSubgroup (fam.p Q))
local notation "pts[" T₀ "," Tp "," S "]" => fam.characteristicShellPoints Q hK C T₀ Tp S
local notation "shell[" T₀ "," Tp "," S "]" => fam.presentedCharacteristicShellLift Q hK C T₀ Tp S
local notation "w[" g "]" => ‖fam.minimalShellHalfModulus hK (g : normOneSubgroup F G).val‖

/-- Polynomially bounded factors with exponentially small weak remainders on the actual shell
representatives give an exponentially small difference of the shell pairing integrals. The
estimate is uniform on the comparable cutoff pairs where the pointwise bounds hold. -/
def CharacteristicShellRemainderStatement {n : ℕ} (eT : V T ≃ₗ[ℝ] (Fin n → ℝ)) : Prop :=
  IsRationalCovering C → ∀ (T₀ : V T) (k₀ : ℝ), 0 ≤ k₀ →
  ∀ (A : Type) (f g f₀ g₀ : A → Y → ℂ),
    let pair (u v : A → Y → ℂ) (a : A) (q : Y) := u a q * star (v a q)
    (∀ a : A, Measurable (f a) ∧ Measurable (g a) ∧ Measurable (f₀ a) ∧ Measurable (g₀ a)) →
    ∀ (M ε : ℝ), 0 < M → 0 < ε → ∀ m : ℕ,
    ∃ B > (0 : ℝ), ∃ decay > (0 : ℝ), ∀ a : A, ∀ Tp S : V T, ‖eT S‖ ≤ k₀ * ‖eT Tp‖ →
      (∀ x ∈ pts[T₀,Tp,S],
        let q := LeftCosetSpace.mk Γ x
        let B := w[x] * (M * (1 + ‖eT Tp‖) ^ m)
        let D := w[x] * (M * Real.exp (-(ε * ‖eT Tp‖)))
        ‖f a q‖ ≤ B ∧ ‖g a q‖ ≤ B ∧ ‖f a q - f₀ a q‖ ≤ D ∧ ‖g a q - g₀ a q‖ ≤ D) →
      let L := shell[T₀,Tp,S]
      IntegrableOn (pair f g a) L dQ ∧ IntegrableOn (pair f₀ g₀ a) L dQ ∧
      ‖(∫ q in L, pair f g a q ∂dQ) - (∫ q in L, pair f₀ g₀ a q ∂dQ)‖ ≤
        B * Real.exp (-(decay * ‖eT Tp‖))

set_option maxHeartbeats 3100000 in
theorem characteristicShellRemainder {n : ℕ} (eT : V T ≃ₗ[ℝ] (Fin n → ℝ)) :
    fam.CharacteristicShellRemainderStatement Q hK C eT := by
  intro hcov T₀ k₀ hk₀ A f g f₀ g₀ pair hmeas M eps hM heps m
  obtain ⟨T₁, C₁, hC₁, hIntegral⟩ := fam.characteristicShellErrorIntegral_of_onPoints Q hK C eT hcov T₀
  let d := Fintype.card (fam.relativeSimpleRoots fam.bot)
  let c := 2 + k₀ + ‖eT T₁‖
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨C₂, hC₂⟩ := ChamberDecay.exists_one_add_pow_mul_exp_neg_le (half_pos heps) (m + d)
  let const := C₁ * c ^ d * (3 * M ^ 2)
  have hconst : 0 < const := by dsimp only [const]; positivity
  refine ⟨const * max C₂ 1, mul_pos hconst (zero_lt_one.trans_le (le_max_right _ _)),
    eps / 2, half_pos heps, fun a Tp S hS hpt => ?_⟩
  intro L
  let r := ‖eT Tp‖
  have hr : 0 ≤ r := norm_nonneg _
  let P := M * (1 + r) ^ m
  let D := M * Real.exp (-(eps * r))
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hDP : D ≤ P := mul_le_mul_of_nonneg_left
    ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg heps.le hr))).trans
      (one_le_pow₀ (le_add_of_nonneg_right hr))) hM.le
  obtain ⟨hf, hg, hf₀, hg₀⟩ := hmeas a
  have hPair : Measurable (pair f g a) := hf.mul (continuous_star.measurable.comp hg)
  have hPair₀ : Measurable (pair f₀ g₀ a) := hf₀.mul (continuous_star.measurable.comp hg₀)
  have hI := hIntegral Tp S (pair f g a) hPair (P ^ 2) (sq_nonneg _) (fun x hx => by
    obtain ⟨h₁, h₂, _, _⟩ := hpt x hx
    change ‖f a (LeftCosetSpace.mk Γ x) * star (g a (LeftCosetSpace.mk Γ x))‖ ≤ _
    rw [norm_mul, norm_star, ← mul_pow]
    exact (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hP)).trans_eq
      (pow_two _).symm)
  have hDiff := hIntegral Tp S (fun q => pair f g a q - pair f₀ g₀ a q)
    (hPair.sub hPair₀) (3 * P * D) (by positivity) (fun x hx => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hpt x hx
      exact (norm_pairing_sub_le (mul_nonneg (norm_nonneg _) hP)
        (mul_nonneg (norm_nonneg _) hD) (mul_le_mul_of_nonneg_left hDP (norm_nonneg _)) h₁ h₂ h₃ h₄).trans_eq
        (by ring))
  have hI₀ : IntegrableOn (pair f₀ g₀ a) L dQ := by
    refine (hI.1.sub hDiff.1).congr (Eventually.of_forall fun q => ?_)
    exact sub_sub_cancel _ _
  refine ⟨hI.1, hI₀, ?_⟩
  rw [← integral_sub hI.1 hI₀]
  have hVol : 1 + ‖eT (Tp + S - T₁)‖ ≤ c * (1 + r) := by
    have hTriangle : ‖eT (Tp + S - T₁)‖ ≤ r + (k₀ * r) + ‖eT T₁‖ := by
      have hsub : eT (Tp + S - T₁) = eT (Tp + S) - eT T₁ := map_sub eT.toLinearMap _ _
      have hadd : eT (Tp + S) = eT Tp + eT S := map_add eT.toLinearMap _ _
      rw [hsub, hadd]
      exact (norm_sub_le (eT Tp + eT S) (eT T₁)).trans
        (add_le_add ((norm_add_le (eT Tp) (eT S)).trans (add_le_add le_rfl hS)) le_rfl)
    have hpos : 0 ≤ (1 + ‖eT T₁‖) * r := by positivity
    dsimp only [c]
    linarith [hTriangle, hpos]
  have hExp : Real.exp (-(eps * r)) = Real.exp (-(eps / 2 * r)) * Real.exp (-(eps / 2 * r)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ C₁ * (1 + ‖eT (Tp + S - T₁)‖) ^ d * (3 * P * D) := hDiff.2
    _ ≤ C₁ * (c * (1 + r)) ^ d * (3 * P * D) := by gcongr
    _ = const * ((1 + r) ^ (m + d) * Real.exp (-(eps / 2 * r))) * Real.exp (-(eps / 2 * r)) := by
      rw [mul_pow, pow_add]
      dsimp only [P, D, const]
      rw [hExp]
      ring
    _ ≤ const * max C₂ 1 * Real.exp (-(eps / 2 * r)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hC₂ r hr).trans (le_max_left _ _)) hconst.le) (Real.exp_nonneg _)

end Langlands.Global.StandardParabolicFamily
