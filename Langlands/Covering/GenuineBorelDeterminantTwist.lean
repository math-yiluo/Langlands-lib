import Langlands.Automorphic.CuspidalDeterminantMultiplier
import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Covering.GenuineBorelFlatFamilies
import Langlands.Covering.GenuineEisensteinSeries

/-! # Common shifts of the Borel parameters on a cover -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.Covering.GenuineAutomorphic

open NumberField MeasureTheory Langlands.GeneralLinear Langlands.Global PrimitiveAdelicHeight
open AdelicBlockDeterminantCharacter
open scoped NNReal

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- The scalar contributed by a common shift `z` of the Borel parameters. -/
def borelDeterminantTwist (x : AdelicGL K r) (z : ℂ) : ℂ :=
  Complex.exp ((Real.log ((determinantNorm K r x : ℝ≥0) : ℝ) : ℂ) * z)

theorem borelDeterminantTwist_ne_zero (x : AdelicGL K r) (z : ℂ) :
    borelDeterminantTwist x z ≠ 0 :=
  Complex.exp_ne_zero _

theorem differentiable_borelDeterminantTwist (x : AdelicGL K r) :
    Differentiable ℂ (borelDeterminantTwist x) :=
  Complex.differentiable_exp.comp (differentiable_id.const_mul _)

/-- The determinant norm is the product of the Iwasawa diagonal idele norms. -/
theorem IsBorelIwasawaDiagonal.determinantNorm_eq_prod {x : AdelicGL K r} {t : Fin r → Ideles K}
    (ht : IsBorelIwasawaDiagonal x t) :
    determinantNorm K r x = ∏ i, IdeleAbsoluteValue.full K (t i) := by
  obtain ⟨b, k, h, hdiag⟩ := ht
  have hk : determinantNorm K r k = 1 :=
    continuousMonoidHom_eq_one_on_compactSubgroup (determinantNorm K r) (standardCompact K r)
      (isCompact_standardCompact K r) h.2.2
  have hb : AdelicGL.determinant K r b = ∏ i, t i := by
    apply Units.ext
    change (b : Matrix (Fin r) (Fin r) (Adeles K)).det = ((∏ i, t i : Ideles K) : Adeles K)
    rw [Matrix.det_of_isUpperTriangular h.2.1, Units.coe_prod]
    exact Finset.prod_congr rfl fun i _ => hdiag i
  rw [h.1, map_mul, hk, mul_one]
  change IdeleAbsoluteValue.full K (AdelicGL.determinant K r b) = _
  rw [hb, map_prod]

/-- Adding the same exponent at every diagonal coordinate multiplies the height character by
the determinant twist. -/
theorem IsBorelIwasawaDiagonal.height_add_const {x : AdelicGL K r} {t : Fin r → Ideles K}
    (ht : IsBorelIwasawaDiagonal x t) (ν : Fin r → ℂ) (z : ℂ) :
    borelHeightCharacter (fun i => ν i + z) t =
      borelDeterminantTwist x z * borelHeightCharacter ν t := by
  have hlog : (Real.log ((determinantNorm K r x : ℝ≥0) : ℝ) : ℂ) =
      ∑ i, Complex.log (((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) : ℂ) := by
    rw [ht.determinantNorm_eq_prod, Units.coe_prod, NNReal.coe_prod,
      Real.log_prod (fun i _ => (IdeleAbsoluteValue.full_pos K (t i)).ne'), Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ =>
      Complex.ofReal_log (IdeleAbsoluteValue.full_pos K (t i)).le
  simp only [borelHeightCharacter_eq_exp_sum, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← hlog, Complex.exp_add, borelDeterminantTwist]
  exact mul_comm _ _

variable {E : Type v} [Group E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- A common parameter shift of the flat family acts by the determinant twist. -/
theorem flatBorelFamily_add_const (f₀ : E → ℂ) (ν : Fin r → ℂ) (z : ℂ) (g : E) :
    flatBorelFamily p f₀ (fun i => ν i + z) g =
      borelDeterminantTwist (p g) z * flatBorelFamily p f₀ ν g := by
  unfold flatBorelFamily
  rw [(exists_isBorelIwasawaDiagonal (p g)).choose_spec.height_add_const, mul_assoc]

private theorem determinantNorm_rationalLift_mul (hs : p.comp s = AdelicGL.rational K r)
    (γ : RationalGL K r) (g : E) :
    determinantNorm K r (p (s γ * g)) = determinantNorm K r (p g) := by
  have hγ : p (s γ) = AdelicGL.rational K r γ := DFunLike.congr_fun hs γ
  simp only [map_mul, hγ, determinantNorm_rational, one_mul]

/-- The determinant twist is constant over the rational cosets in the defining sum. -/
theorem genuineEisensteinSeries_flat_add_const (hs : p.comp s = AdelicGL.rational K r)
    (B : BlockShape r) (f₀ : E → ℂ) (ν : Fin r → ℂ) (z : ℂ) (g : E) :
    genuineEisensteinSeries s B (flatBorelFamily p f₀ (fun i => ν i + z)) g =
      borelDeterminantTwist (p g) z * genuineEisensteinSeries s B (flatBorelFamily p f₀ ν) g := by
  simp_rw [genuineEisensteinSeries, flatBorelFamily_add_const, borelDeterminantTwist,
    determinantNorm_rationalLift_mul hs]
  exact tsum_mul_left

variable [TopologicalSpace E]

/-- The chosen lift of an upper unitriangular element projects to determinant norm one. -/
theorem determinantNorm_borelUnipotentLift (U : UnipotentLiftFamily p s)
    (X : Matrix (Fin r) (Fin r) (Adeles K)) :
    determinantNorm K r (p (borelUnipotentLift U X)) = 1 := by
  let φ : E →* ℝ≥0ˣ := (determinantNorm K r).toMonoidHom.comp p
  change φ (List.ofFn fun j : Fin r => borelColumnLift U X j.rev).prod = 1
  rw [map_list_prod, List.map_ofFn]
  apply List.prod_eq_one
  rw [List.forall_mem_ofFn_iff]
  intro j
  change determinantNorm K r (p (borelColumnLift U X j.rev)) = 1
  rw [borelColumnLift, U.isUnipotentLift]
  change IdeleAbsoluteValue.full K (determinant (blockUnipotent _ _)) = 1
  rw [determinant_blockUnipotent, map_one]

private theorem determinantNorm_intertwiningArgument (U : UnipotentLiftFamily p s)
    (w : Equiv.Perm (Fin r)) (X : Matrix (Fin r) (Fin r) (Adeles K)) (g : E) :
    determinantNorm K r (p ((s (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
      borelUnipotentLift U X * g)) = determinantNorm K r (p g) := by
  have hw : p (s (GroupScheme.GeneralLinear.permGL K w)) =
      AdelicGL.rational K r (GroupScheme.GeneralLinear.permGL K w) :=
    DFunLike.congr_fun U.comp_rational _
  simp only [map_mul, map_inv, hw, determinantNorm_rational, inv_one,
    determinantNorm_borelUnipotentLift U, mul_one, one_mul]

/-- The intertwining integral acquires the same determinant twist as the inducing family. -/
theorem borelIntertwiningIntegral_flat_add_const (U : UnipotentLiftFamily p s)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (w : Equiv.Perm (Fin r))
    (f₀ : E → ℂ) (ν : Fin r → ℂ) (z : ℂ) (g : E) :
    borelIntertwiningIntegral U μ w (flatBorelFamily p f₀ (fun i => ν i + z)) g =
      borelDeterminantTwist (p g) z * borelIntertwiningIntegral U μ w
        (flatBorelFamily p f₀ ν) g := by
  simp_rw [borelIntertwiningIntegral, borelIntertwiningIntegrand, flatBorelFamily_add_const,
    borelDeterminantTwist, determinantNorm_intertwiningArgument U]
  exact integral_const_mul _ _

/-- Removing the target height makes the scalar comparison for the intertwining integral
invariant under a common shift. -/
theorem borelIntertwiningIntegral_height_mul_add_const_iff (U : UnipotentLiftFamily p s)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (w : Equiv.Perm (Fin r))
    (f₀ : E → ℂ) (ν : Fin r → ℂ) (z : ℂ) (g : E) {t : Fin r → Ideles K}
    (ht : IsBorelIwasawaDiagonal (p g) t) (m : ℂ) :
    borelIntertwiningIntegral U μ w (flatBorelFamily p f₀ (fun i => ν i + z)) g =
      borelHeightCharacter (fun i => ν (w⁻¹ i) + z) t * m ↔
    borelIntertwiningIntegral U μ w (flatBorelFamily p f₀ ν) g =
      borelHeightCharacter (fun i => ν (w⁻¹ i)) t * m := by
  rw [borelIntertwiningIntegral_flat_add_const, ht.height_add_const, mul_assoc]
  exact ⟨mul_left_cancel₀ (borelDeterminantTwist_ne_zero _ _), congrArg (_ * ·)⟩

end Langlands.Covering.GenuineAutomorphic
