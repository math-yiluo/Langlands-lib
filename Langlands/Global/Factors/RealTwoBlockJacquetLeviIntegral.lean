import Langlands.Global.Factors.RealTwoBlockJacquetBounds
import Langlands.Global.RankinSelberg.RealGodementOpenCellConvergence

/-! # The Levi Jacquet integral of a standard section of `GL_(r+t+2)(ℝ)` -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator Manifold ContDiff

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open MeasureTheory
open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open RealGodement RealGodementProfiles RealIwasawa PrincipalSeriesExtension GramFormula

private local instance (d : ℕ) : MeasurableSpace (GeneralLinear.upperUnipotent d ℝ) := borel _
private local instance (d : ℕ) : BorelSpace (GeneralLinear.upperUnipotent d ℝ) := ⟨rfl⟩

/-! ## One block in the chamber -/

section Block

variable {n : ℕ} (a : ℝˣ) {p : Fin (n + 1) → Fin 2} {z : Fin (n + 1) → ℂ}

theorem blockMap_eq_additiveJacquetIntegral (hz : z ∈ realSpectralChamber n)
    {ψ : Matrix.unitaryGroup (Fin (n + 1)) ℝ → ℂ} (hψ : IsCompactProfile p ψ) :
    blockMap a p z ψ = additiveJacquetIntegral a (standardSection z ψ) := by
  rw [blockMap_of a p z hψ, canonicalJacquetMap_agrees a p hz]

theorem integrable_additiveJacquetKernel_standardSection (hz : z ∈ realSpectralChamber n)
    {ψ : Matrix.unitaryGroup (Fin (n + 1)) ℝ → ℂ} (hψ : IsCompactProfile p ψ)
    (g : Langlands.GeneralLinear (n + 1) ℝ) :
    Integrable (additiveJacquetKernel a (standardSection z ψ) g) (upperStepHaar n a) :=
  integrable_additiveJacquetKernel_of_mem_principalSeries a
    (RealStrictCharacterLanglandsQuotient.isSignedPower (characterList p z))
    (isStrictlyDominant_characterList p hz) (standardSection_mem hψ z).1.1 g

theorem abs_det_weylLong_mul (u : GeneralLinear.upperUnipotent (n + 1) ℝ)
    (m : Langlands.GeneralLinear (n + 1) ℝ) :
    |((weylLong (n + 1) ℝ * u.val * m : Langlands.GeneralLinear (n + 1) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det| =
      |(m : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det| := by
  have hw : |((weylLong (n + 1) ℝ : Langlands.GeneralLinear (n + 1) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det| = 1 := by
    have h := congrArg (fun g : Langlands.GeneralLinear (n + 1) ℝ =>
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det) (weylLong_mul_self (n + 1) ℝ)
    simp only [Units.val_mul, Matrix.det_mul, Units.val_one, Matrix.det_one] at h
    have : |((weylLong (n + 1) ℝ : Langlands.GeneralLinear (n + 1) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det| ^ 2 = 1 := by rw [sq_abs, sq, h]
    nlinarith [abs_nonneg ((weylLong (n + 1) ℝ : Langlands.GeneralLinear (n + 1) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det]
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
    Langlands.RankinSelberg.unipotent_det u, mul_one, abs_mul, hw, one_mul]

end Block

variable {r t : ℕ}

local notation "G" => Langlands.GeneralLinear (r + t + 2) ℝ
local notation "UN" => Matrix.unitaryGroup (Fin (r + t + 2)) ℝ
local notation "U₁" => Matrix.unitaryGroup (Fin (r + 1)) ℝ
local notation "U₂" => Matrix.unitaryGroup (Fin (t + 1)) ℝ

theorem halfModulusExp_weylLong_mul (u₁ : GeneralLinear.upperUnipotent (r + 1) ℝ)
    (u₂ : GeneralLinear.upperUnipotent (t + 1) ℝ) (m₁ : Langlands.GeneralLinear (r + 1) ℝ)
    (m₂ : Langlands.GeneralLinear (t + 1) ℝ) :
    halfModulusExp (weylLong (r + 1) ℝ * u₁.val * m₁) (weylLong (t + 1) ℝ * u₂.val * m₂) =
      halfModulusExp (r := r) (t := t) m₁ m₂ := by
  unfold halfModulusExp
  rw [abs_det_weylLong_mul, abs_det_weylLong_mul]

/-- On the Levi subgroup a standard section of an orthogonal profile is the half modulus times a
finite sum of products of block standard sections. -/
theorem standardSection_leviPair_mul_eq_sum (ζ₁ : Fin (r + 1) → ℂ) (ζ₂ : Fin (t + 1) → ℂ)
    (φ : UN → ℂ) (k : UN) {M : ℕ} {nodes : Fin M → U₂} {e : Fin M → U₂ → ℂ}
    (hdec : ∀ κ₁ κ₂, profileSlice φ k (κ₁, κ₂) = ∑ j, profileSlice φ k (κ₁, nodes j) * e j κ₂)
    (m₁ : Langlands.GeneralLinear (r + 1) ℝ) (m₂ : Langlands.GeneralLinear (t + 1) ℝ) :
    standardSection (blockCat ζ₁ ζ₂) φ
        ((blockShape r t).leviEmbedding ℝ (leviPair m₁ m₂) * Unitary.toUnits k) =
      halfModulusExp m₁ m₂ * ∑ j, standardSection ζ₁ (fun κ₁ => profileSlice φ k (κ₁, nodes j)) m₁ *
        standardSection ζ₂ (e j) m₂ := by
  rw [standardSection_leviPair_mul]
  congr 1
  have h1 : ∀ ψ : U₁ → ℂ, standardSection ζ₁ ψ m₁ = Complex.exp (∑ a : Fin (r + 1),
      (alpha m₁ a : ℂ) * (ζ₁ a + (((r + 1 : ℕ) : ℂ) - 1) / 2 - ((a : ℕ) : ℂ))) * ψ (kpartU m₁) := by
    intro ψ
    rw [standardSection_eq']
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have h2 : ∀ ψ : U₂ → ℂ, standardSection ζ₂ ψ m₂ = Complex.exp (∑ b : Fin (t + 1),
      (alpha m₂ b : ℂ) * (ζ₂ b + (((t + 1 : ℕ) : ℂ) - 1) / 2 - ((b : ℕ) : ℂ))) * ψ (kpartU m₂) := by
    intro ψ
    rw [standardSection_eq']
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [h1, h2]
  have hφ : φ (compactLevi (kpartU m₁, kpartU m₂) * k) =
      ∑ j, profileSlice φ k (kpartU m₁, nodes j) * e j (kpartU m₂) :=
    hdec (kpartU m₁) (kpartU m₂)
  rw [hφ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring


variable {p₁ : Fin (r + 1) → Fin 2} {p₂ : Fin (t + 1) → Fin 2}

/-- The integrand of the Jacquet integral of the Levi subgroup applied to the restriction of a
standard section of `GL_(r+t+2)(ℝ)` to `diag(m₁, m₂) k`. -/
def leviJacquetKernel (a : ℝˣ) (F : G → ℂ) (k : UN) (m₁ : Langlands.GeneralLinear (r + 1) ℝ)
    (m₂ : Langlands.GeneralLinear (t + 1) ℝ)
    (u : GeneralLinear.upperUnipotent (r + 1) ℝ × GeneralLinear.upperUnipotent (t + 1) ℝ) : ℂ :=
  F ((blockShape r t).leviEmbedding ℝ
      (leviPair (weylLong (r + 1) ℝ * u.1.val * m₁) (weylLong (t + 1) ℝ * u.2.val * m₂)) *
        Unitary.toUnits k) *
    ((Whittaker.standardCharacter (realScaledCharacter a) r u.1 : ℂ) *
      (Whittaker.standardCharacter (realScaledCharacter a) t u.2 : ℂ))

/-- **The Levi Jacquet integral in the chamber.** For block exponents in the strict chambers the
Levi Jacquet integral of the restriction of a standard section to `diag(m₁, m₂) k` converges and
equals the half modulus of `diag(m₁, m₂)` times the Levi coefficient of the profile slice at `k`. -/
theorem leviJacquetKernel_integral (a : ℝˣ) {ζ₁ : Fin (r + 1) → ℂ} {ζ₂ : Fin (t + 1) → ℂ}
    (hζ₁ : ζ₁ ∈ realSpectralChamber r) (hζ₂ : ζ₂ ∈ realSpectralChamber t) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) (k : UN) (m₁ : Langlands.GeneralLinear (r + 1) ℝ)
    (m₂ : Langlands.GeneralLinear (t + 1) ℝ) :
    Integrable (leviJacquetKernel a (standardSection (blockCat ζ₁ ζ₂) φ) k m₁ m₂)
        ((upperStepHaar r a).prod (upperStepHaar t a)) ∧
      ∫ u, leviJacquetKernel a (standardSection (blockCat ζ₁ ζ₂) φ) k m₁ m₂ u
          ∂((upperStepHaar r a).prod (upperStepHaar t a)) =
        halfModulusExp m₁ m₂ * leviMap a p₁ p₂ ζ₁ ζ₂ (profileSlice φ k) m₁ m₂ := by
  have := upperStepHaar_isHaar r a
  have := upperStepHaar_isHaar t a
  have hl := isLeviProfile_profileSlice hφ k
  obtain ⟨M, nodes, e, he, hdec⟩ := exists_decomposition hl
  set c : Fin M → U₁ → ℂ := fun j κ₁ => profileSlice φ k (κ₁, nodes j)
  have hc (j : Fin M) : IsCompactProfile p₁ (c j) := hl.left (nodes j)
  have he' (j : Fin M) : IsCompactProfile p₂ (e j) := rightSlices_le hl (he j)
  have hK : leviJacquetKernel a (standardSection (blockCat ζ₁ ζ₂) φ) k m₁ m₂ = fun u =>
      halfModulusExp m₁ m₂ * ∑ j, additiveJacquetKernel a (standardSection ζ₁ (c j)) m₁ u.1 *
        additiveJacquetKernel a (standardSection ζ₂ (e j)) m₂ u.2 := by
    funext u
    unfold leviJacquetKernel additiveJacquetKernel
    rw [standardSection_leviPair_mul_eq_sum ζ₁ ζ₂ φ k hdec, halfModulusExp_weylLong_mul,
      mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint (j : Fin M) : Integrable (fun u : GeneralLinear.upperUnipotent (r + 1) ℝ ×
      GeneralLinear.upperUnipotent (t + 1) ℝ =>
        additiveJacquetKernel a (standardSection ζ₁ (c j)) m₁ u.1 *
          additiveJacquetKernel a (standardSection ζ₂ (e j)) m₂ u.2)
      ((upperStepHaar r a).prod (upperStepHaar t a)) :=
    (integrable_additiveJacquetKernel_standardSection a hζ₁ (hc j) m₁).mul_prod
      (integrable_additiveJacquetKernel_standardSection a hζ₂ (he' j) m₂)
  refine ⟨?_, ?_⟩
  · rw [hK]
    exact (integrable_finsetSum _ fun j _ => hint j).const_mul _
  · rw [hK, integral_const_mul, integral_finsetSum _ fun j _ => hint j,
      leviMap_eq_sum hl he hdec]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_prod_mul, blockMap_eq_additiveJacquetIntegral a hζ₁ (hc j),
      blockMap_eq_additiveJacquetIntegral a hζ₂ (he' j)]
    rfl

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
