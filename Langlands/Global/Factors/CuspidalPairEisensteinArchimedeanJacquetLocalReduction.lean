import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetProductSection
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetMeasure
import Langlands.Global.Factors.CuspidalArchimedeanParameterExistenceProof
import Langlands.Global.Factors.CuspidalPairFiniteLayer

/-! # The archimedean Jacquet integral of a cuspidal pair from the local integrals

`CuspidalPairEisensteinArchimedeanJacquetLocalReductionStatement` says that the local real and
complex two-block statements `ArchimedeanTwoBlockJacquetStatement` imply
`CuspidalPairEisensteinArchimedeanJacquetStatement`, and
`cuspidalPairEisensteinArchimedeanJacquetLocalReduction` proves it. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open scoped Classical Matrix.Norms.Operator

namespace Langlands.Global

open MeasureTheory NumberField Automorphic RankinSelbergGlobal
open CuspidalPairEisenstein CuspidalPairEisenstein.ArchimedeanJacquet
open LocalFactor.Archimedean HeckeFunctionalEquation

theorem CuspidalPairEisenstein.ArchimedeanJacquet.le_sum_abs {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (i : ι) : σ i ≤ ∑ j, |σ j| :=
  (le_abs_self (σ i)).trans
    (Finset.single_le_sum (f := fun j => |σ j|) (fun j _ => abs_nonneg (σ j)) (Finset.mem_univ i))

/-- The local real and complex two-block Jacquet statements imply the archimedean Jacquet
statement for a pair of cuspidal Whittaker spaces. -/
def CuspidalPairEisensteinArchimedeanJacquetLocalReductionStatement : Prop :=
  ArchimedeanTwoBlockJacquetStatement → CuspidalPairEisensteinArchimedeanJacquetStatement.{u}

set_option maxHeartbeats 4000000 in
/-- The reduction: multiply local sections, local continuations and local Haar measures over the
archimedean places. -/
theorem cuspidalPairEisensteinArchimedeanJacquetLocalReduction :
    CuspidalPairEisensteinArchimedeanJacquetLocalReductionStatement.{u} := by
  intro hloc F _ _ _ r t T T' _ _ ψ hψ S W W' hW hW' s₀ _
  have hdiag : ∀ x : F, CuspidalPairEisensteinLocalNumerator.unitaryCharacter ψ hψ
      (diagonal F x) = 1 := fun x =>
    CuspidalPairEisensteinLocalNumerator.unitaryCharacter_diagonal ψ hψ x
  choose aR haR using
    CuspidalPairFunctionalEquation.exists_isRealAdditiveComponent
      (CuspidalPairEisensteinLocalNumerator.unitaryCharacter ψ hψ) hdiag
  choose aC haC using
    CuspidalPairFunctionalEquation.exists_isComplexAdditiveComponent
      (CuspidalPairEisensteinLocalNumerator.unitaryCharacter ψ hψ) hdiag
  choose dR hdR using (cuspidalArchimedeanParameterExistence F r T).1
  choose dC hdC using (cuspidalArchimedeanParameterExistence F r T).2
  choose dR' hdR' using (cuspidalArchimedeanParameterExistence F t (dualRealization T')).1
  choose dC' hdC' using (cuspidalArchimedeanParameterExistence F t (dualRealization T')).2
  have hlocR := fun v : {v : InfinitePlace F // v.IsReal} =>
    hloc.1 r t (dR v) (dR' v) (hdR v).1 (hdR' v).1 (aR v) s₀
  have hlocC := fun w : {v : InfinitePlace F // v.IsComplex} =>
    hloc.2 r t (dC w) (dC' w) (hdC w).1 (hdC' w).1 (aC w) s₀
  unfold LocalJacquet.HasRegularJacquetIntegral at hlocR hlocC
  choose fR hfR cR hcRm hcRa hcR0 σR hσR using hlocR
  choose fC hfC cC hcCm hcCa hcC0 σC hσC using hlocC
  obtain ⟨f, hfval, hf⟩ := isInducedSection_placeProduct W W'
    (fun v => realWhittakerModel r (dR v) (aR v)) (fun v => realWhittakerModel t (dR' v) (aR v))
    (fun w => complexWhittakerModel r (dC w) (aC w))
    (fun w => complexWhittakerModel t (dC' w) (aC w))
    (fun a b => exists_whittakerSpace_placeProduct T ψ hψ S hW dR hdR dC hdC aR haR aC haC
      _ (fun v => (a v).2) _ (fun w => (b w).2))
    (fun a b => exists_whittakerSpace_placeProduct (dualRealization T') ψ hψ S hW' dR' hdR'
      dC' hdC' aR haR aC haC _ (fun v => (a v).2) _ (fun w => (b w).2))
    fR fC hfR hfC
  obtain ⟨κ, hκ, hint⟩ := exists_integral_components (F := F) r t
  refine ⟨f, hf, fun s => (κ : ℂ) * ((∏ v, cR v s) * ∏ w, cC w s), ?_, ?_, ?_, ?_⟩
  · exact (MeromorphicOn.const _).fun_mul ((MeromorphicOn.fun_prod fun v _ => hcRm v).fun_mul
      (MeromorphicOn.fun_prod fun w _ => hcCm w))
  · exact analyticAt_const.fun_mul ((Finset.analyticAt_fun_prod _ fun v _ => hcRa v).fun_mul
      (Finset.analyticAt_fun_prod _ fun w _ => hcCa w))
  · refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne') (mul_ne_zero ?_ ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun v _ => hcR0 v
    · exact Finset.prod_ne_zero_iff.mpr fun w _ => hcC0 w
  refine ⟨(∑ v, |σR v|) + ∑ w, |σC w|, fun s hs => ?_⟩
  have hsR : ∀ v, σR v < s.re := fun v =>
    lt_of_le_of_lt ((le_sum_abs σR v).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun w _ => abs_nonneg (σC w)))) hs
  have hsC : ∀ w, σC w < s.re := fun w =>
    lt_of_le_of_lt ((le_sum_abs σC w).trans (le_add_of_nonneg_left
      (Finset.sum_nonneg fun v _ => abs_nonneg (σR v)))) hs
  have hfun : jacquetIntegrand ψ f.val s = fun X =>
      (∏ v, LocalJacquet.jacquetIntegrand ℝ r t
          (fun x => (realScaledCharacter (aR v)).complex x) (fR v) s (realMatrixComponent v X)) *
        ∏ w, LocalJacquet.jacquetIntegrand ℂ r t
          (fun x => (complexScaledCharacter (aC w)).complex x) (fC w) s
            (complexMatrixComponent w X) := by
    funext X
    rw [hfval]
    exact jacquetIntegrand_placeProduct ψ hψ aR haR aC haC fR fC s X
  obtain ⟨hI, hE⟩ := hint
    (fun v => LocalJacquet.jacquetIntegrand ℝ r t
      (fun x => (realScaledCharacter (aR v)).complex x) (fR v) s)
    (fun w => LocalJacquet.jacquetIntegrand ℂ r t
      (fun x => (complexScaledCharacter (aC w)).complex x) (fC w) s)
    (fun v => (hσR v s (hsR v)).1) (fun w => (hσC w s (hsC w)).1)
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hI
  · rw [hfun]
    refine Eq.trans ?_ hE.symm
    have h1 := Finset.prod_congr (s₁ := Finset.univ) rfl
      fun v (_ : v ∈ Finset.univ) => (hσR v s (hsR v)).2
    have h2 := Finset.prod_congr (s₁ := Finset.univ) rfl
      fun w (_ : w ∈ Finset.univ) => (hσC w s (hsC w)).2
    exact congrArg (fun z => (κ : ℂ) * z) (congrArg₂ (· * ·) h1 h2)

end Langlands.Global
