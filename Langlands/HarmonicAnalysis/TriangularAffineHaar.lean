import Langlands.HarmonicAnalysis.TriangularAffineHaarStatement
import Langlands.HarmonicAnalysis.TriangularTranslationProof
import Langlands.HarmonicAnalysis.FiniteProductMeasureScaling

/-!
# Inversion and Haar scaling of a triangular affine map
-/

open MeasureTheory Function
open scoped BigOperators NNReal

namespace Langlands.HarmonicAnalysis

universe u v

variable {I : Type u} [Fintype I] {X : I → Type v}
  [∀ i, AddCommGroup (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalAddGroup (X i)]

/-- A triangular translation of a finite product has a continuous inverse. -/
private def triangularTranslationHomeomorph (rank : I → ℕ)
    (b : (∀ i, X i) → ∀ i, X i) (hb : Continuous b)
    (htri : ∀ i x y, (∀ j, rank j < rank i → x j = y j) → b x i = b y i) :
    (∀ i, X i) ≃ₜ (∀ i, X i) := by
  let step (y x : ∀ i, X i) : ∀ i, X i := fun i => y i - b x i
  let N := Finset.univ.sup rank + 1
  have hAgree (y : ∀ i, X i) (n : ℕ) (x x' : ∀ i, X i) (i : I) (hi : rank i < n) :
      (step y)^[n] x i = (step y)^[n] x' i := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      simp only [iterate_succ_apply', step, sub_right_inj]
      exact htri i _ _ fun j hj => ih j (by omega)
  have hRank (i : I) : rank i < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := rank) (Finset.mem_univ i))
  have hFixed (y : ∀ i, X i) : step y ((step y)^[N] 0) = (step y)^[N] 0 := by
    rw [← iterate_succ_apply' (f := step y) N (0 : ∀ i, X i), iterate_succ_apply]
    exact funext fun i => hAgree y N (step y 0) 0 i (hRank i)
  have hInverseContinuous (n : ℕ) : Continuous fun y => (step y)^[n] 0 := by
    induction n with
    | zero => simpa only [iterate_zero_apply] using continuous_const
    | succ n ih =>
      refine continuous_pi fun i => ?_
      simp only [iterate_succ_apply', step]
      exact continuous_sub.comp
        ((continuous_apply i).prodMk ((continuous_apply i).comp (hb.comp ih)))
  refine
    { toFun := fun x i => b x i + x i
      invFun := fun y => (step y)^[N] 0
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := hb.add continuous_id
      continuous_invFun := hInverseContinuous N }
  · intro x
    let y := fun i => b x i + x i
    have hx : step y x = x := by
      funext i
      simp [step, y]
    change (step y)^[N] 0 = x
    rw [← iterate_fixed hx N]
    exact funext fun i => hAgree y N 0 x i (hRank i)
  · intro y
    funext i
    have hi := congrFun (hFixed y) i
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hi).symm

/-- Separate the triangular correction from the coordinatewise scaling. -/
theorem triangularAffineHaar : TriangularAffineHaarStatement.{u, v} := by
  intro I _ X _ _ _ _ _ _ rank D f hf htri μ _ _ c hMap
  let Δ := Homeomorph.piCongrRight fun i => (D i).toHomeomorph
  let b : (∀ i, X i) → ∀ i, X i := fun x i => (D i).symm (f x i) - x i
  have hb : Continuous b := continuous_pi fun i =>
    ((D i).symm.continuous.comp ((continuous_apply i).comp hf)).sub (continuous_apply i)
  have hLower (i : I) (x y : ∀ i, X i) (h : ∀ j, rank j < rank i → x j = y j) :
      b x i = b y i := by
    simpa [b, map_sub] using congrArg (D i).symm (htri i x y h)
  let shear := triangularTranslationHomeomorph rank b hb hLower
  let e := shear.trans Δ
  have he : (e : (∀ i, X i) → ∀ i, X i) = f := by
    funext x i
    change D i (((D i).symm (f x i) - x i) + x i) = f x i
    rw [sub_add_cancel, ContinuousAddEquiv.apply_symm_apply]
  have hShear : MeasurePreserving shear (Measure.pi μ) (Measure.pi μ) :=
    finiteTriangularTranslation _ _ μ rank b hb.measurable hLower
  have hFinite (i : I) : SigmaFinite (Measure.map (D i) (μ i)) := by
    rw [hMap i]
    infer_instance
  refine ⟨e, he, ?_⟩
  change Measure.map (Δ ∘ shear) (Measure.pi μ) = _
  rw [← Measure.map_map Δ.continuous.measurable hShear.measurable, hShear.map_eq]
  change Measure.map (fun x i => D i (x i)) (Measure.pi μ) = _
  rw [Measure.pi_map_pi (f := fun i => ⇑(D i))
    (fun i => (D i).continuous.measurable.aemeasurable)]
  simp_rw [hMap, pi_nnreal_smul]

end Langlands.HarmonicAnalysis
