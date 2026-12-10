import Langlands.Covering.KazhdanPatterson.KPComplexSimplePolar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # The complex rank-one disk chart in angular coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean Langlands.GeneralLinear Set
open scoped ComplexConjugate ContDiff Manifold Matrix Matrix.Norms.Operator

private theorem norm_diskAnglePhase (θ : ℝ) : ‖polarPhase 1 θ‖ = 1 := by
  simp [polarPhase, Complex.norm_exp, Complex.mul_re]

private theorem normSq_diskAnglePoint (t θ : ℝ) :
    Complex.normSq (t • polarPhase 1 θ) = t ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, norm_smul, norm_diskAnglePhase, mul_one, Real.norm_eq_abs, sq_abs]

private def diskAngleMatrix (a : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let y := Real.sin a.1 • polarPhase 1 a.2
  !![(Real.cos a.1 : ℂ), -y; conj y, (Real.cos a.1 : ℂ)]

private theorem diskAngleMatrix_det (a : ℝ × ℝ) : (diskAngleMatrix a).det = 1 := by
  rw [diskAngleMatrix, Matrix.det_fin_two_of, neg_mul, sub_neg_eq_add, Complex.mul_conj,
    ← pow_two, ← Complex.ofReal_pow, ← Complex.ofReal_add, normSq_diskAnglePoint,
    Real.cos_sq_add_sin_sq, Complex.ofReal_one]

/-- The disk matrix with the radial coordinate written as a sine. -/
def complexDiskAngleCompact (a : ℝ × ℝ) : GeneralLinear 2 ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (diskAngleMatrix a) (by simp [diskAngleMatrix_det])

/-- The sine parameter gives a smooth chart on the whole angle plane that agrees with the
disk chart for signed radial coordinate in `[-1,1]`. -/
def KPComplexDiskAngleChartStatement : Prop :=
  ContMDiff 𝓘(ℝ, ℝ × ℝ) (matrixModel ℂ 2) ∞ complexDiskAngleCompact ∧
    ∀ t ∈ Icc (-1 : ℝ) 1, ∀ θ : ℝ,
      complexDiskAngleCompact (Real.arcsin t, θ) = complexDiskCompact (t • polarPhase 1 θ)

theorem kpComplexDiskAngleChart : KPComplexDiskAngleChartStatement := by
  refine ⟨?_, fun t ht θ => ?_⟩
  · have hy : ContDiff ℝ ∞ (fun a : ℝ × ℝ => Real.sin a.1 • polarPhase 1 a.2) := by
      apply (Real.contDiff_sin.comp contDiff_fst).smul
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp
    have hc : ContDiff ℝ ∞ (fun a : ℝ × ℝ => (Real.cos a.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_fst)
    have h : ∀ i j : Fin 2, ContDiff ℝ ∞ (fun a => diskAngleMatrix a i j) := by
      intro i j
      fin_cases i <;> fin_cases j
      · exact hc
      · exact hy.neg
      · exact Complex.conjCLE.contDiff.comp hy
      · exact hc
    let m : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := Matrix.ofLinearEquiv ℝ
    have hM : ContDiff ℝ ∞ diskAngleMatrix :=
      m.toLinearMap.toContinuousLinearMap.contDiff.comp
        (contDiff_pi.2 fun i => contDiff_pi.2 fun j => h i j)
    let e := Units.isOpenEmbedding_val (R := Matrix (Fin 2) (Fin 2) ℂ)
    have he := (contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
      (n := ∞) e).comp (hM.contMDiff.contMDiffOn (s := (univ : Set (ℝ × ℝ))))
      (show MapsTo diskAngleMatrix univ (range (Units.val : GeneralLinear 2 ℂ →
          Matrix (Fin 2) (Fin 2) ℂ)) from fun a _ => ⟨complexDiskAngleCompact a, rfl⟩)
    apply contMDiffOn_univ.mp
    apply he.congr
    intro a _
    exact (e.toOpenPartialHomeomorph_left_inv (f := Units.val)
      (x := complexDiskAngleCompact a)).symm
  · apply Units.ext
    rw [complexDiskCompact_val]
    change diskAngleMatrix (Real.arcsin t, θ) = complexDiskMatrix (t • polarPhase 1 θ)
    simp only [diskAngleMatrix, complexDiskMatrix, Real.sin_arcsin' ht, Real.cos_arcsin,
      normSq_diskAnglePoint]

end Langlands.KazhdanPatterson
