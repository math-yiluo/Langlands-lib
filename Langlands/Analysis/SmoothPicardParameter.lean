import Langlands.Analysis.CompactContinuousMapPostcomposition
import Langlands.Analysis.CompactIntervalPrimitive
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Smooth Picard solutions for a vector field linear in a parameter -/

open Filter Set
open scoped ContDiff Topology

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {a b : ℝ} [Fact (a ≤ b)]

/-- A family with a prescribed initial value solving the differential equation
    on the interior of a fixed compact time interval for parameters near zero. -/
def IsLocalPicardSolutionFamily (A : E → P →L[ℝ] E) (x₀ : E) (c : Icc a b)
    (γ : P → C(Icc a b, E)) : Prop :=
  ∀ᶠ p in 𝓝 (0 : P), γ p c = x₀ ∧ ∀ t ∈ Ioo a b,
    HasDerivAt (ContinuousMap.IccExtendCM (γ p))
      (A (ContinuousMap.IccExtendCM (γ p) t) p) t

/-- Near the zero parameter, the solution of `x' = A(x) p` depends smoothly on `p`
    in the supremum norm. The derivative in the parameter at zero is the
    primitive of the constant field `A(x₀) p`. -/
theorem exists_contDiffAt_picardSolution {A : E → P →L[ℝ] E} (hA : ContDiff ℝ ∞ A)
    (x₀ : E) (c : Icc a b) :
    ∃ γ : P → C(Icc a b, E), γ 0 = ContinuousMap.const (Icc a b) x₀ ∧
      ContDiffAt ℝ ∞ γ 0 ∧
      (∀ t : Icc a b, HasFDerivAt (fun p => γ p t) (((t : ℝ) - (c : ℝ)) • A x₀) 0) ∧
      IsLocalPicardSolutionFamily A x₀ c γ := by
  let Y := C(Icc a b, E)
  let γ₀ : Y := ContinuousMap.const (Icc a b) x₀
  let base : P × Y := (0, γ₀)
  let J : Y →L[ℝ] Y := compactIntervalPrimitiveCLM c
  let K : P →L[ℝ] C(Icc a b, P) := ContinuousLinearMap.const ℝ (Icc a b)
  let applyFamily : C(Icc a b, P →L[ℝ] E) →L[ℝ] C(Icc a b, P) →L[ℝ] Y :=
    continuousMapPointwiseApply
  let B (y : Y) : C(Icc a b, P) →L[ℝ] Y :=
    applyFamily ((⟨A, hA.continuous⟩ : C(E, P →L[ℝ] E)).comp y)
  have hApply : ContDiff ℝ ∞ (⇑applyFamily) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(Icc a b, P →L[ℝ] E))
      (F := C(Icc a b, P) →L[ℝ] Y) applyFamily
  have hB : ContDiff ℝ ∞ B := hApply.comp (contDiff_continuousMap_postcomp hA)
  have hB_apply (y : Y) (p : P) (t : Icc a b) : B y (K p) t = A (y t) p := rfl
  let M (q : P × Y) := (B q.2 - B γ₀) (K q.1)
  have hM : ContDiff ℝ ∞ M :=
    ((hB.comp contDiff_snd).sub contDiff_const).clm_apply (K.contDiff.comp contDiff_fst)
  have hM₀ : HasFDerivAt M (0 : P × Y →L[ℝ] Y) base := by
    have hfirst := (((hB.differentiable (by simp) γ₀).hasFDerivAt.comp base
      (ContinuousLinearMap.snd ℝ P Y).hasFDerivAt).sub_const (B γ₀))
    have hsecond := (K.comp (ContinuousLinearMap.fst ℝ P Y)).hasFDerivAt (x := base)
    simpa [M, base] using hfirst.clm_apply hsecond
  let R (q : P × Y) : P × Y := (q.1, q.2 - J (M q))
  have hR : ContDiffAt ℝ ∞ R base :=
    (contDiff_fst.prodMk (contDiff_snd.sub (J.contDiff.comp hM))).contDiffAt
  let idEquiv := ContinuousLinearEquiv.refl ℝ (P × Y)
  have hR' : HasFDerivAt R (idEquiv : P × Y →L[ℝ] P × Y) base := by
    have hd := (ContinuousLinearMap.fst ℝ P Y).hasFDerivAt (x := base)
    have he := (ContinuousLinearMap.snd ℝ P Y).hasFDerivAt (x := base)
    have hj := J.hasFDerivAt.comp base hM₀
    have hId : (ContinuousLinearMap.fst ℝ P Y).prod (ContinuousLinearMap.snd ℝ P Y) =
        (idEquiv : P × Y →L[ℝ] P × Y) := ContinuousLinearMap.ext fun _ => rfl
    have h := hd.prodMk (he.sub hj)
    rwa [ContinuousLinearMap.comp_zero, sub_zero, hId] at h
  have hRbase : R base = base := by simp [R, M, base]
  let inv := hR.localInverse hR' (by simp)
  have hinv : ContDiffAt ℝ ∞ inv base := by
    rw [← hRbase]
    exact hR.to_localInverse hR' (by simp)
  have hstrict := hR.hasStrictFDerivAt' hR' (by simp)
  have hinv' : HasFDerivAt inv (ContinuousLinearMap.id ℝ (P × Y)) base := by
    rw [← hRbase]
    exact hstrict.to_localInverse.hasFDerivAt
  have hinvbase : inv base = base := by
    have h : inv (R base) = base := hR.localInverse_apply_image hR' (by simp)
    rwa [hRbase] at h
  let k : P →L[ℝ] Y := J.comp ((B γ₀).comp K)
  let L (p : P) : P × Y := (p, γ₀ + k p)
  have hL₀ : L 0 = base := by simp [L, base]
  have hLdiff : ContDiffAt ℝ ∞ L 0 :=
    (contDiff_id.prodMk (contDiff_const.add k.contDiff)).contDiffAt
  have hL' : HasFDerivAt L ((ContinuousLinearMap.id ℝ P).prod k) 0 :=
    (ContinuousLinearMap.id ℝ P).hasFDerivAt.prodMk (k.hasFDerivAt.const_add γ₀)
  let γ (p : P) : Y := (inv (L p)).2
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · simp [γ, hL₀, hinvbase, base, γ₀]
  · have h : ContDiffAt ℝ ∞ inv (L 0) := by rwa [hL₀]
    exact contDiff_snd.contDiffAt.comp 0 (h.comp 0 hLdiff)
  · intro t
    let ev := (ContinuousMap.evalCLM ℝ t).comp (ContinuousLinearMap.snd ℝ P Y)
    have h' : HasFDerivAt inv (ContinuousLinearMap.id ℝ (P × Y)) (L 0) := by rwa [hL₀]
    have h := ev.hasFDerivAt.comp (0 : P) (h'.comp (0 : P) hL')
    have hDeriv : ev.comp ((ContinuousLinearMap.id ℝ (P × Y)).comp
        ((ContinuousLinearMap.id ℝ P).prod k)) = ((t : ℝ) - (c : ℝ)) • A x₀ := by
      ext1 p
      change compactIntervalPrimitiveCLM c (B γ₀ (K p)) t = ((t : ℝ) - (c : ℝ)) • A x₀ p
      have heq : B γ₀ (K p) = ContinuousMap.const (Icc a b) (A x₀ p) :=
        ContinuousMap.ext fun s => hB_apply γ₀ p s
      rw [heq, compactIntervalPrimitiveCLM_apply_const]
    rwa [hDeriv] at h
  · unfold IsLocalPicardSolutionFamily
    have hinvEq : ∀ᶠ q in 𝓝 base, R (inv q) = q := hRbase ▸ hstrict.eventually_right_inverse
    have hLnear : Tendsto L (𝓝 (0 : P)) (𝓝 base) := hL₀ ▸ hLdiff.continuousAt
    filter_upwards [hLnear.eventually hinvEq] with p hp
    have hfst : (inv (L p)).1 = p := congrArg Prod.fst hp
    have hsnd := congrArg Prod.snd hp
    change γ p - J ((B (γ p) - B γ₀) (K (inv (L p)).1)) = γ₀ + J (B γ₀ (K p)) at hsnd
    rw [hfst, sub_apply, map_sub] at hsnd
    have hPicard : γ p = γ₀ + J (B (γ p) (K p)) := by
      calc
        γ p = (γ p - (J (B (γ p) (K p)) - J (B γ₀ (K p)))) +
            J (B (γ p) (K p)) - J (B γ₀ (K p)) := by abel
        _ = γ₀ + J (B (γ p) (K p)) := by rw [hsnd]; abel
    refine ⟨?_, fun t ht => ?_⟩
    · rw [hPicard]
      change x₀ + compactIntervalPrimitiveCLM c (B (γ p) (K p)) c = x₀
      rw [compactIntervalPrimitiveCLM_apply_base, add_zero]
    · have h := (hasDerivAt_IccExtendCM_compactIntervalPrimitiveCLM c
        (B (γ p) (K p)) ht).const_add x₀
      rw [hB_apply] at h
      rw [ContinuousMap.IccExtendCM_of_mem (Ioo_subset_Icc_self ht)]
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      simp only [ContinuousMap.IccExtendCM_of_mem hs]
      nth_rw 1 [hPicard]
      rfl

end Langlands.Analysis
