import Langlands.Global.RankinSelberg.RealBlockSmoothSection
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Taylor coefficient operators for real block multipliers -/

noncomputable section

open Filter Langlands.Archimedean Langlands.LocalFactor.Archimedean
open scoped Matrix Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

open RealBlockFrobeniusMap RealBlockMultiplier

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

/-- The degree `m` Taylor coefficient of a scalar multiplier, taken separately on each mode. -/
def blockMultiplierCoefficient (μ : ℂ → ℤ → ℂ) (c : ℂ) (m : ℕ) (j : ℤ) : ℂ :=
  iteratedDeriv m (fun z => μ z j) c / (m.factorial : ℂ)

/-- Symmetry and the target window condition pass from a family of multipliers to its Taylor
coefficients when the compact data are fixed. -/
theorem isBlockFrobData_blockMultiplierCoefficient
    {n : ℕ} {ds es : List RealBlock} {p : ℕ} {ε : ℤ} {σ c : ℂ}
    {μ : ℂ → ℤ → ℂ}
    (h : ∀ᶠ z in 𝓝 c, IsBlockFrobData n ds es p ε σ (μ z)) (m : ℕ) :
    IsBlockFrobData n ds es p ε σ (blockMultiplierCoefficient μ c m) := by
  refine { h.self_of_nhds with sym := ?_, induced_p := ?_ }
  · intro j hj
    have hsym : (fun z => μ z (-j)) =ᶠ[𝓝 c] fun z => σ * μ z j :=
      h.mono fun _ hz => hz.sym j hj
    unfold blockMultiplierCoefficient
    rw [hsym.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, mul_div_assoc]
  · intro d hd j hj hwindow
    have hz : (fun z => μ z j) =ᶠ[𝓝 c] fun _ => (0 : ℂ) :=
      h.mono fun _ hz => hz.induced_p d hd j hj hwindow
    simp [blockMultiplierCoefficient, hz.iteratedDeriv_eq m]

variable {r : ℕ}

local notation:max "D" r:max ds:max =>
  DerivativeSmoothVectors (matrixModel ℝ (r + 1)) (representation (n := r + 1) ds)

/-- An eventual block family with polynomially bounded mode derivatives has a continuous
linear extension of every coefficient map to genuine smooth vectors. -/
theorem exists_continuous_blockMultiplierCoefficients
    {ds es : List RealBlock} {p : ℕ} {ε : ℤ} {σ c : ℂ} {μ : ℂ → ℤ → ℂ}
    (h : ∀ᶠ z in 𝓝 c, IsBlockFrobData (r + 1) ds es p ε σ (μ z))
    (d : ℕ)
    (hbound : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℤ,
      ‖iteratedDeriv m (fun z => μ z j) c‖ ≤ B * ((j.natAbs : ℝ) + 1) ^ d) :
    ∃ T : ℕ → (D r ds →L[ℂ] D r es), ∀ m f,
      T m (compactFiniteEquiv ds f).val =
        (compactFiniteEquiv es (blockFrobMap (isBlockFrobData_blockMultiplierCoefficient h m) f)).val := by
  have hdegree (m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℤ,
      ‖blockMultiplierCoefficient μ c m j‖ ≤ B * (max 1 |(j : ℝ)|) ^ d := by
    obtain ⟨B, hB, hBμ⟩ := hbound m
    refine ⟨(B / (m.factorial : ℝ)) * 2 ^ d, by positivity, fun j => ?_⟩
    have hfac : 0 < (m.factorial : ℝ) := by positivity
    have hmode : (j.natAbs : ℝ) + 1 ≤ 2 * max 1 |(j : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      linarith [le_max_left (1 : ℝ) |(j : ℝ)|, le_max_right (1 : ℝ) |(j : ℝ)|]
    rw [blockMultiplierCoefficient, norm_div, Complex.norm_natCast]
    calc
      _ ≤ (B * ((j.natAbs : ℝ) + 1) ^ d) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right (hBμ j) hfac.le
      _ ≤ (B * (2 * max 1 |(j : ℝ)|) ^ d) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmode d) hB) hfac.le
      _ = _ := by rw [mul_pow]; ring
  have hT (m : ℕ) : ∃ T : D r ds →L[ℂ] D r es, ∀ f,
      T (compactFiniteEquiv ds f).val =
        (compactFiniteEquiv es (blockFrobMap (isBlockFrobData_blockMultiplierCoefficient h m) f)).val := by
    obtain ⟨B, hB, hBμ⟩ := hdegree m
    exact exists_continuous_blockFrobMap_compact
      (isBlockFrobData_blockMultiplierCoefficient h m) d hB hBμ
  choose T hT using hT
  exact ⟨T, hT⟩

/-- Taylor coefficient operators for a polynomially bounded real block multiplier family. -/
def RealBlockMultiplierTaylorExtensionStatement : Prop :=
  ∀ (r : ℕ) (ds es : List RealBlock) (p : ℕ) (ε : ℤ) (σ c : ℂ)
    (μ : ℂ → ℤ → ℂ) (d : ℕ)
    (h : ∀ᶠ z in 𝓝 c, IsBlockFrobData (r + 1) ds es p ε σ (μ z)),
    (∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℤ,
      ‖iteratedDeriv m (fun z => μ z j) c‖ ≤ B * ((j.natAbs : ℝ) + 1) ^ d) →
    ∃ T : ℕ → (D r ds →L[ℂ] D r es), ∀ m f,
      T m (compactFiniteEquiv ds f).val =
        (compactFiniteEquiv es (blockFrobMap (isBlockFrobData_blockMultiplierCoefficient h m) f)).val

theorem realBlockMultiplierTaylorExtension : RealBlockMultiplierTaylorExtensionStatement :=
  fun _ _ _ _ _ _ _ _ d h hbound => exists_continuous_blockMultiplierCoefficients h d hbound

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
