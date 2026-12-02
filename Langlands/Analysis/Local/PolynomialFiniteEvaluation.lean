import Langlands.Global.EisensteinEvaluationMatrix
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Finite sampling bounds for polynomial values over normed extensions -/

noncomputable section

namespace Langlands.Analysis

open MvPolynomial

universe u v w

variable {F : Type u} [NormedField F] {E : Type v} [NormedField E] [NormedAlgebra F E]
  {ι : Type w}

private def evalBoxBound (R : ℝ) (p : MvPolynomial ι F) : ℝ :=
  ∑ s ∈ p.support, ‖p.coeff s‖ * ∏ j ∈ s.support, R ^ s j

private theorem evalBoxBound_nonneg (R : ℝ) (hR : 0 ≤ R) (p : MvPolynomial ι F) :
    0 ≤ evalBoxBound R p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => pow_nonneg hR _)

private theorem norm_eval₂_le_evalBoxBound (R : ℝ) (y : ι → E) (hy : ∀ j, ‖y j‖ ≤ R)
    (p : MvPolynomial ι F) : ‖eval₂ (algebraMap F E) y p‖ ≤ evalBoxBound R p := by
  rw [eval₂_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul, norm_algebraMap', norm_prod]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hy j) _)) (norm_nonneg _)

/-- A finite set of base-field samples controls all values of all polynomials of
bounded degree on a fixed norm box over a normed extension. The same finite set
and comparison constant work for every compatible normed extension. -/
def PolynomialFiniteEvaluationFiniteIndexStatement (F : Type u) [NormedField F] [Infinite F]
    (ι : Type w) [Finite ι] : Prop :=
  ∀ (d : ℕ) (R : ℝ), 0 ≤ R →
    ∃ (S : Finset (ι → F)) (C : ℝ), 0 < C ∧ ∀ p : MvPolynomial ι F, p.totalDegree ≤ d →
      ∀ (E : Type v) [NormedField E] [NormedAlgebra F E] (y : ι → E), (∀ j, ‖y j‖ ≤ R) →
        ∃ x ∈ S, ‖eval₂ (algebraMap F E) y p‖ ≤ C * ‖eval x p‖

/-- A finite set of base-field samples controls all values of all polynomials of
bounded degree on a fixed norm box over a normed extension. The same finite set
and comparison constant work for every compatible normed extension. -/
def PolynomialFiniteEvaluationStatement (F : Type u) [NormedField F] (ι : Type w)
    [Infinite F] [Finite ι] : Prop :=
  ∀ (d : ℕ) (R : ℝ), 0 ≤ R →
    ∃ (S : Finset (ι → F)) (C : ℝ), 0 < C ∧ ∀ p : MvPolynomial ι F, p.totalDegree ≤ d →
      ∀ (E : Type v) [NormedField E] [NormedAlgebra F E] (y : ι → E), (∀ j, ‖y j‖ ≤ R) →
        ∃ x ∈ S, ‖eval₂ (algebraMap F E) y p‖ ≤ C * ‖eval x p‖

theorem polynomialFiniteEvaluation [Infinite F] [Finite ι] :
    PolynomialFiniteEvaluationStatement.{u, v, w} F ι := by
  classical
  intro d R hR
  let V := restrictTotalDegree ι F d
  let f : V →ₗ[F] ((ι → F) → F) :=
    { toFun := fun p x => eval x p.val
      map_add' := fun p q => funext fun x => (eval x).map_add _ _
      map_smul' := fun a p => funext fun x => smul_eval x p.val a }
  have hf : Function.Injective f :=
    fun p q hpq => Subtype.ext (MvPolynomial.funext (congrFun hpq))
  obtain ⟨nodes, e, he⟩ := Langlands.Global.EisensteinJet.exists_evaluationEquiv f hf
  let I := Fin (Module.finrank F V)
  let b (i : I) : V := e.symm (Pi.single i 1)
  let S := insert (0 : ι → F) (Finset.univ.image nodes)
  have hS : S.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let C := 1 + ∑ i : I, evalBoxBound R (b i).val
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ i : I, evalBoxBound R (b i).val :=
      Finset.sum_nonneg fun i _ => evalBoxBound_nonneg R hR (b i).val
    dsimp [C]
    linarith
  refine ⟨S, C, hC, fun p hp E _ _ y hy => ?_⟩
  let q : V := ⟨p, (mem_restrictTotalDegree ι d p).mpr hp⟩
  obtain ⟨x, hx, hxMax⟩ := Finset.exists_mem_eq_sup' hS (fun x => ‖eval x p‖)
  have hnodes (i : I) : ‖eval (nodes i) p‖ ≤ ‖eval x p‖ := by
    rw [← hxMax]
    exact Finset.le_sup' (fun z => ‖eval z p‖)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem nodes (Finset.mem_univ i)))
  have hExpansion : (∑ i : I, eval (nodes i) p • (b i).val) = p := by
    have hQ : (∑ i : I, e q i • Pi.single i 1) = e q := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left rfl]
      · intro i _ hij
        rw [ite_eq_right (Ne.symm hij)]
      · exact fun h => (h (Finset.mem_univ j)).elim
    have hE := congrArg (fun z => (e.symm z).val) hQ
    simpa only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, b, e.symm_apply_apply,
      he, f, LinearMap.coe_mk, AddHom.coe_mk, q] using hE
  let P := eval₂Hom (algebraMap F E) y
  have hPEq : P p = ∑ i : I, algebraMap F E (eval (nodes i) p) * P (b i).val := by
    conv_lhs => rw [← hExpansion]
    simp only [map_sum, smul_eq_C_mul, map_mul, P, eval₂Hom_C]
  refine ⟨x, hx, ?_⟩
  change ‖P p‖ ≤ C * ‖eval x p‖
  rw [hPEq]
  calc
    _ ≤ ∑ i : I, ‖algebraMap F E (eval (nodes i) p) * P (b i).val‖ := norm_sum_le _ _
    _ ≤ ∑ i : I, evalBoxBound R (b i).val * ‖eval x p‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_algebraMap', mul_comm (evalBoxBound R (b i).val)]
      exact mul_le_mul (hnodes i) (norm_eval₂_le_evalBoxBound R y hy _) (norm_nonneg _)
        (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

end Langlands.Analysis
