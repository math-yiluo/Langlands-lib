import Langlands.Stabilization.Local.RealInversionSign
import Langlands.Stabilization.Local.RealInversionCompact
import Langlands.Stabilization.Local.CompactExtensionProof
import Mathlib.Analysis.Complex.Circle

/-! # Extending a character equivariant for inversion -/

noncomputable section
namespace Langlands.Stabilization.Local.RealInversion

open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NNReal ComplexConjugate

universe u

private def circleUnit : Circle →ₜ* ℂˣ where
  toMonoidHom := Circle.toUnits
  continuous_toFun := Continuous.of_coeHom_comp continuous_subtype_val

private theorem polar (z : ℂˣ) :
    ∃ (u : Circle) (a : ℂˣ), z = circleUnit u * (a * conjugate a) := by
  let r : ℝ≥0ˣ := Units.mk0 ‖z.val‖₊ (nnnorm_ne_zero_iff.mpr z.ne_zero)
  let a := positiveUnit (positiveSqrt r)
  have ha : a * conjugate a = positiveUnit r := by
    have hconj : conjugate a = a := by
      apply Units.ext
      exact Complex.conj_ofReal _
    rw [hconj, ← sq]
    exact (map_pow positiveUnit (positiveSqrt r) 2).symm.trans
      (congrArg positiveUnit (positiveSqrt_sq r))
  let t := z / positiveUnit r
  have ht : ‖t.val‖ = 1 := by
    unfold t
    rw [Units.val_div_eq_div_val]
    change ‖z.val / (↑‖z.val‖ : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr z.ne_zero)]
  let u : Circle := ⟨t.val, mem_sphere_zero_iff_norm.mpr ht⟩
  refine ⟨u, a, ?_⟩
  rw [ha, show circleUnit u = t from Units.ext rfl]
  exact (div_mul_cancel _ _).symm

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E]
  {w : InfinitePlace E} (hw : w.IsRamified F) {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)

include hσ in
private theorem local_norm (a : ℂˣ) :
    atComplex hw.isComplex (a * conjugate a) ∈ (normProduct σ).range := by
  refine ⟨atComplex hw.isComplex a, ?_⟩
  rw [map_mul, ← conjugate_atComplex hw hσ]
  rfl

include hσ in
private theorem circle_test (u : Circle)
    (hu : atComplex hw.isComplex (circleUnit u) ∈ (normProduct σ).range) : circleUnit u = 1 := by
  have hc : conjugate (circleUnit u) = circleUnit u := by
    apply atComplex_injective hw.isComplex
    rw [← conjugate_atComplex hw hσ]
    obtain ⟨x, hx⟩ := hu
    rw [← hx]
    change ideleClassEquiv σ.toRingEquiv (x * ideleClassEquiv σ.toRingEquiv x) =
      x * ideleClassEquiv σ.toRingEquiv x
    rw [map_mul, act_twice]
    exact mul_comm (ideleClassEquiv σ.toRingEquiv x) x
  have hsq : (circleUnit u).val ^ 2 = 1 := by
    rw [sq]
    conv => lhs; rhs; rw [← hc]
    change (u : ℂ) * conj (u : ℂ) = 1
    simp [Complex.mul_conj]
  rcases sq_eq_one_iff.mp hsq with he | he
  · exact Units.ext he
  · rw [show circleUnit u = -1 from Units.ext he] at hu
    exact (not_norm_neg_one hw hσ hu).elim

include hσ in
theorem local_criterion (z : ℂˣ) :
    atComplex hw.isComplex z ∈ (normProduct σ).range ↔ ∃ a : ℂˣ, a * conjugate a = z := by
  constructor
  · intro hz
    obtain ⟨u, a, rfl⟩ := polar z
    rw [map_mul] at hz
    have hu := ((normProduct σ).range.mul_mem_cancel_right (local_norm hw hσ a)).mp hz
    exact ⟨a, by rw [circle_test hw hσ u hu, one_mul]⟩
  · rintro ⟨a, rfl⟩
    exact local_norm hw hσ a

private theorem extend_along_quotient (hσ : σ ≠ 1)
    (hcl : IsClosed ((normProduct σ).range : Set (IdeleClasses E)))
    (hco : CompactSpace (IdeleClasses E ⧸ (normProduct σ).range))
    (χ : ℂˣ →ₜ* ℂˣ) (hχ : ∀ z, χ (conjugate z) = (χ z)⁻¹) :
    ∃ ψ : IdeleClasses E →ₜ* ℂˣ, ψ.comp (atComplex hw.isComplex) = χ ∧
      ∀ a, ψ (ideleClassEquiv σ.toRingEquiv a) = (ψ a)⁻¹ := by
  let P := (normProduct σ).range
  have : P.Normal := by
    constructor
    intro a ha b
    rwa [mul_comm b a, mul_assoc, mul_inv_cancel, mul_one]
  let : CommGroup (IdeleClasses E ⧸ P) :=
    { (inferInstance : Group (IdeleClasses E ⧸ P)) with
      mul_comm := by
        intro a b
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
        exact congrArg (QuotientGroup.mk' P) (mul_comm x y) }
  let q : IdeleClasses E →ₜ* (IdeleClasses E ⧸ P) :=
    ⟨QuotientGroup.mk' P, QuotientGroup.continuous_mk⟩
  let i := q.comp ((atComplex hw.isComplex).comp circleUnit)
  have hker (u : Circle) (hu : i u = 1) : (χ.comp circleUnit) u = 1 := by
    have hmem : atComplex hw.isComplex (circleUnit u) ∈ P := (QuotientGroup.eq_one_iff _).mp hu
    change χ (circleUnit u) = 1
    rw [circle_test hw hσ u hmem, map_one]
  have he : CompactExtension.Statement.{u,0} := CompactExtension.extend
  unfold CompactExtension.Statement at he
  obtain ⟨φ, hφ⟩ := (he (G := IdeleClasses E ⧸ P) (H := Circle) i (χ.comp circleUnit)).mpr hker
  let ψ := φ.comp q
  have hψ (x : IdeleClasses E) : ψ (normProduct σ x) = 1 := by
    have hq : q (normProduct σ x) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
    change φ (q (normProduct σ x)) = 1
    rw [hq, map_one]
  refine ⟨ψ, ?_, ?_⟩
  · apply ContinuousMonoidHom.ext
    intro z
    obtain ⟨u, a, rfl⟩ := polar z
    have hu : ψ (atComplex hw.isComplex (circleUnit u)) = χ (circleUnit u) :=
      DFunLike.congr_fun hφ u
    have ha : ψ (atComplex hw.isComplex (a * conjugate a)) = 1 := by
      obtain ⟨x, hx⟩ := local_norm hw hσ a
      exact (congrArg ψ hx.symm).trans (hψ x)
    change ψ (atComplex hw.isComplex (circleUnit u * (a * conjugate a))) = _
    rw [map_mul (atComplex hw.isComplex), map_mul ψ, hu, ha, mul_one,
      map_mul χ, map_mul χ, hχ, mul_inv_cancel, mul_one]
  · intro a
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul]
    exact hψ a

/-- The real-place inversion case of X.9. -/
theorem globalize : Statement.{u} := by
  intro F E _ _ _ _ _ _ w hw σ hσ
  obtain ⟨hcl, hco⟩ := compact_quotient σ hw.isComplex
  exact ⟨hcl, hco, local_criterion hw hσ, extend_along_quotient hw hσ hcl hco⟩

end Langlands.Stabilization.Local.RealInversion
