import Langlands.Stabilization.Local.Archimedean.RealJumpCancellation
import Langlands.Stabilization.Local.Archimedean.SingularDerivativeBoundProof

/-! # Matching one-sided limits of derivatives at a real wall -/

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace Langlands.Stabilization.Local.Archimedean
open SingularDerivativeBoundProof

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => MvPolynomial (Fin n) ℂ

/-- Locality of the operator on the compact chart requires no smoothness. -/
private lemma operator_congr {s : Set E} (hs : IsOpen s) {g h : E → ℂ}
    (he : EqOn g h s) (U : P) : EqOn (constantCoefficientOperator U g)
      (constantCoefficientOperator U h) s := by
  intro x hx
  apply Finset.sum_congr rfl
  intro m _
  have aux (l : List (Fin n)) : EqOn (foldPartial l m g) (foldPartial l m h) s := by
    induction l with
    | nil => exact he
    | cons i l ih => exact iterate_partial_eqOn hs ih i _
  rw [show euclideanMonomialOperator m g x = euclideanMonomialOperator m h x from
    aux (List.finRange n) hx]

/-- On the split chart, only the two modified functions need to be smooth. -/
private lemma operator_difference {s : Set E} (hs : IsOpen s) {g h f : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g s) (hh : ContDiffOn ℝ ∞ h s) (he : EqOn f (g - h) s) (U : P) :
    EqOn (constantCoefficientOperator U f)
      (constantCoefficientOperator U g - constantCoefficientOperator U h) s := by
  intro x hx
  simp only [Pi.sub_apply, constantCoefficientOperator, ← Finset.sum_sub_distrib, ← mul_sub]
  apply Finset.sum_congr rfl
  intro m _
  have aux (l : List (Fin n)) :
      EqOn (foldPartial l m f) (foldPartial l m g - foldPartial l m h) s := by
    induction l with
    | nil => exact he
    | cons i l ih =>
      simp only [foldPartial_cons]
      generalize m i = k
      induction k with
      | zero => exact ih
      | succ k hk =>
        intro y hy
        have hd {p : E → ℂ} (hp : ContDiffOn ℝ ∞ p s) :
            DifferentiableAt ℝ ((euclideanPartial i)^[k] (foldPartial l m p)) y :=
          ((contDiffOn_iterate_partial hs (contDiffOn_foldPartial hs hp l m) i k).contDiffAt
            (hs.mem_nhds hy)).differentiableAt (by simp)
        simp only [Function.iterate_succ_apply', Pi.sub_apply, euclideanPartial]
        rw [(hk.eventuallyEq_of_mem (hs.mem_nhds hy)).fderiv_eq, fderiv_sub (hd hg) (hd hh)]
        rfl
  exact congrArg (U.coeff m * ·) (aux (List.finRange n) hx)

/-- Subtract the modified jumps on each reflection eigenspace (MW IX.8.2 (9)). -/
theorem realJumpCancellation : RealJumpCancellationStatement := by
  intro n W s t hs ht hline hcompact I J L L' K K' hI hJ dI dJ eL eK
  have he : EqOn (J - I) (W.modified J L' - W.modified I L) s := by
    intro x hx
    simp only [Pi.sub_apply, RealWall.modified, eL hx, add_sub_add_right_eq_sub]
  have matchesEigen (U : MvPolynomial (Fin n) ℂ)
      (hu : W.reflection U = U ∨ W.reflection U = -U) :
      ∃ a : ℂ, Tendsto (fun r => constantCoefficientOperator U (J - I) (W.line r))
          (𝓝[>] (0 : ℝ)) (𝓝 a) ∧
        Tendsto (fun r => constantCoefficientOperator U (J - I) (W.line r))
          (𝓝[<] (0 : ℝ)) (𝓝 a) := by
    obtain ⟨a, b, c, ha, hb, hc, hpos, hneg⟩ := hI U
    obtain ⟨a', b', c', ha', hb', hc', hpos', hneg'⟩ := hJ U
    have eq : a' - a = b' - b := by
      rcases hu with hu | hu
      · rw [hpos hu, hpos' hu]
      · have hcEq : c' = c := tendsto_nhds_unique (hc'.congr'
          (hcompact.mono fun _ hr => operator_congr ht eK (W.cayley U) hr)) hc
        rw [← sub_eq_zero, sub_sub_sub_comm, hneg' hu, hneg hu, hcEq, sub_self]
    have hem := hline.mono (fun _ hr => (operator_difference hs dJ dI he U hr).symm)
    refine ⟨a' - a, (ha'.sub ha).congr' (hem.filter_mono (nhdsGT_le_nhdsNE _)), ?_⟩
    rw [eq]
    exact (hb'.sub hb).congr' (hem.filter_mono (nhdsLT_le_nhdsNE _))
  intro U
  obtain ⟨a, ha, ha'⟩ :=
    matchesEigen (U + W.reflection U) (.inl (by rw [map_add, W.involution, add_comm]))
  obtain ⟨b, hb, hb'⟩ :=
    matchesEigen (U - W.reflection U) (.inr (by rw [map_sub, W.involution, neg_sub]))
  have decomp (x : EuclideanSpace ℝ (Fin n)) : ((2 : ℂ)⁻¹ *
      (constantCoefficientOperator (U + W.reflection U) (J - I) x +
       constantCoefficientOperator (U - W.reflection U) (J - I) x)) =
       constantCoefficientOperator U (J - I) x := by
    simp only [← evalOp_apply, map_add, map_sub]
    ring
  exact ⟨(2 : ℂ)⁻¹ * (a + b),
    ((ha.add hb).const_mul _).congr' (.of_forall fun r => decomp (W.line r)),
    ((ha'.add hb').const_mul _).congr' (.of_forall fun r => decomp (W.line r))⟩

end Langlands.Stabilization.Local.Archimedean
