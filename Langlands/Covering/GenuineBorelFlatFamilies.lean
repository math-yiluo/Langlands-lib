import Langlands.Covering.GenuineEisensteinContinuation
import Langlands.Global.AdelicGLCompactIwasawa
import Langlands.Global.AdelicGroupNormOneFunctorial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Flat families from the adelic Borel height -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global NumberField PrimitiveAdelicHeight
open scoped NNReal

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

private def diagonalNorm (i : Fin r) : upperTriangularSubgroup r (Adeles K) →ₜ* ℝ≥0ˣ where
  toFun b := IdeleAbsoluteValue.full K (upperTriangularDiagonal K r b i)
  map_one' := by
    change IdeleAbsoluteValue.full K (upperTriangularDiagonal K r 1 i) = 1
    have h : upperTriangularDiagonal K r 1 i = 1 := Units.ext (Matrix.one_apply_eq i)
    rw [h, map_one]
  map_mul' b b' := by
    change IdeleAbsoluteValue.full K (upperTriangularDiagonal K r (b * b') i) =
      IdeleAbsoluteValue.full K (upperTriangularDiagonal K r b i) *
        IdeleAbsoluteValue.full K (upperTriangularDiagonal K r b' i)
    rw [← map_mul]
    congr 1
    apply Units.ext
    exact diag_mul_of_isUpperTriangular b.property b'.property i
  continuous_toFun := (IdeleAbsoluteValue.full K).continuous.comp
    ((continuous_apply i).comp (continuous_upperTriangularDiagonal K r))

/-- Every adelic point has a tuple of Iwasawa diagonal ideles. -/
theorem exists_isBorelIwasawaDiagonal (x : AdelicGL K r) :
    ∃ t, IsBorelIwasawaDiagonal x t := by
  obtain ⟨b, k, h⟩ := exists_isStandardIwasawaFactorization K r x
  exact ⟨diagonalUnit b h.2.1, b, k, h, fun _ => rfl⟩

/-- The absolute values of the diagonal ideles are independent of the Iwasawa factorization. -/
theorem IsBorelIwasawaDiagonal.norm_eq {x : AdelicGL K r} {t t' : Fin r → Ideles K}
    (h : IsBorelIwasawaDiagonal x t) (h' : IsBorelIwasawaDiagonal x t') (i : Fin r) :
    IdeleAbsoluteValue.full K (t i) = IdeleAbsoluteValue.full K (t' i) := by
  obtain ⟨β, κ, hβ, ht⟩ := h
  obtain ⟨β', κ', hβ', ht'⟩ := h'
  let B := upperTriangularSubgroup r (Adeles K)
  let C := (standardCompact K r).comap B.subtype
  have hC : IsCompact (C : Set B) :=
    (isClosed_adelicUpperTriangular K r).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_standardCompact K r)
  let b : B := ⟨β, hβ.2.1⟩
  let b' : B := ⟨β', hβ'.2.1⟩
  have hd : β⁻¹ * β' = κ * κ'⁻¹ := by
    calc
      β⁻¹ * β' = β⁻¹ * (β' * κ') * κ'⁻¹ := by simp [mul_assoc]
      _ = β⁻¹ * (β * κ) * κ'⁻¹ := by rw [← hβ'.1, hβ.1]
      _ = κ * κ'⁻¹ := by simp [← mul_assoc]
  have hb : b⁻¹ * b' ∈ C := by
    change β⁻¹ * β' ∈ standardCompact K r
    rw [hd]
    exact (standardCompact K r).mul_mem hβ.2.2 ((standardCompact K r).inv_mem hβ'.2.2)
  let φ : B →ₜ* ℝ≥0ˣ := diagonalNorm i
  have htriv : φ (b⁻¹ * b') = 1 :=
    continuousMonoidHom_eq_one_on_compactSubgroup φ C hC hb
  have hunit : upperTriangularDiagonal K r b i = t i := Units.ext (ht i)
  have hunit' : upperTriangularDiagonal K r b' i = t' i := Units.ext (ht' i)
  calc
    IdeleAbsoluteValue.full K (t i) = φ b := congrArg (IdeleAbsoluteValue.full K) hunit.symm
    _ = φ (b * (b⁻¹ * b')) := by rw [map_mul, htriv, mul_one]
    _ = φ b' := by simp [← mul_assoc]
    _ = IdeleAbsoluteValue.full K (t' i) := congrArg (IdeleAbsoluteValue.full K) hunit'

/-- The Borel height character is the exponential of the sum of logarithmic heights. -/
theorem borelHeightCharacter_eq_exp_sum (ν : Fin r → ℂ) (t : Fin r → Ideles K) :
    borelHeightCharacter ν t =
      Complex.exp (∑ i, Complex.log (((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) : ℂ) *
        ν i) := by
  rw [borelHeightCharacter, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  exact Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (IdeleAbsoluteValue.full_pos K (t i)).ne') (ν i)

/-- The Borel height character is entire in the complex parameter. -/
theorem differentiable_borelHeightCharacter (t : Fin r → Ideles K) :
    Differentiable ℂ (fun ν : Fin r → ℂ => borelHeightCharacter ν t) := by
  simp_rw [borelHeightCharacter_eq_exp_sum]
  exact Complex.differentiable_exp.comp
    (Differentiable.fun_sum fun i _ => (differentiable_apply i).const_mul _)

variable {E : Type v} [Group E]

/-- The flat family through `f₀`, formed using the Borel Iwasawa height of `p g`. -/
def flatBorelFamily (p : E →* AdelicGL K r) (f₀ : E → ℂ) (ν : Fin r → ℂ) (g : E) : ℂ :=
  borelHeightCharacter ν (exists_isBorelIwasawaDiagonal (p g)).choose * f₀ g

/-- The chosen family satisfies the height formula for every Iwasawa diagonal. -/
theorem isFlatBorelFamily_flatBorelFamily (p : E →* AdelicGL K r) (f₀ : E → ℂ) :
    IsFlatBorelFamily p f₀ (flatBorelFamily p f₀) := by
  intro ν g t ht
  have h := (exists_isBorelIwasawaDiagonal (p g)).choose_spec
  unfold flatBorelFamily borelHeightCharacter
  simp only [h.norm_eq ht]

/-- The height formula determines a flat family uniquely. -/
theorem IsFlatBorelFamily.eq_flatBorelFamily {p : E →* AdelicGL K r} {f₀ : E → ℂ}
    {F : (Fin r → ℂ) → E → ℂ} (hF : IsFlatBorelFamily p f₀ F) : F = flatBorelFamily p f₀ := by
  funext ν g
  exact hF ν g _ (exists_isBorelIwasawaDiagonal (p g)).choose_spec

@[simp]
theorem flatBorelFamily_zero (p : E →* AdelicGL K r) (f₀ : E → ℂ) :
    flatBorelFamily p f₀ 0 = f₀ := by
  funext g
  simp [flatBorelFamily, borelHeightCharacter]

/-- Evaluation at a fixed group element makes a flat family an entire scalar function. -/
theorem IsFlatBorelFamily.differentiable {p : E →* AdelicGL K r} {f₀ : E → ℂ}
    {F : (Fin r → ℂ) → E → ℂ} (hF : IsFlatBorelFamily p f₀ F) (g : E) :
    Differentiable ℂ (fun ν => F ν g) := by
  rw [hF.eq_flatBorelFamily]
  exact (differentiable_borelHeightCharacter
    (exists_isBorelIwasawaDiagonal (p g)).choose).mul_const (f₀ g)

end Langlands.Covering.GenuineAutomorphic
