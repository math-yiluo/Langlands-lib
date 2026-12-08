import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentImageReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedHermitianTransposeProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernelProof
import Mathlib.Algebra.Module.Projective

/-! # Pairings of reflected segment quotients from a nonzero reverse intertwiner -/

noncomputable section

open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear LeviTensor

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

variable {F : Type} [RCLike F] [MeasurableSpace F] {P : ParameterSystem F}

private theorem ker_quotient_eq_ker_reverse {n : ℕ} {B : BlockShape n}
    {δ : Blocks F B} {s : Fin B.length → ℂ} {J : Block F n}
    (hKernel : ReverseInducedKernelFor F P)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ x, IsDiscreteSeriesBlock P (δ i) x)
    (hs : Antitone fun i => (s i).re)
    (A : InducedMap δ s (permutedBlocks Fin.revPerm δ) (permutedParameter Fin.revPerm s))
    (hA : A.1 ≠ 0) (hJ : J.IsIrreducibleAdmissible)
    (q : inducedKFinite δ s →ₗ[ℂ] J.KFinite)
    (hq : q ∈ HarishChandraPair.coefficientIntertwiners (inducedRep δ s) (inducedLie δ s)
      J.gkRep J.gkLie) (hqs : Function.Surjective q) :
    LinearMap.ker q = LinearMap.ker A.1 := by
  have : Nontrivial J.KFinite := hJ.1.1
  have hq0 : q ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : J.KFinite)
    obtain ⟨f, rfl⟩ := hqs v
    intro h
    exact hv (by simp [h])
  obtain ⟨hqK, hqL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hq
  have hAinter := HarishChandraPair.mem_coefficientIntertwiners.mp A.2
  exact (eq_ker_of_largest_proper hqK hqL hJ.1 hq0
    (isGKSubmodule_ker_of_intertwine hAinter.1 hAinter.2)
    (fun h => hA (LinearMap.ker_eq_top.mp h)) (hKernel n B δ hδ s hs A)).symm

private abbrev segmentExponents (k : ℕ) (a : ℝ) (i : Fin (k + 1)) : ℂ :=
  ((a + k - (i : ℕ) : ℝ) : ℂ)

/-- A nonzero reverse intertwiner on the descending segment induction gives an invariant
Hermitian pairing separating the quotients of the segment and its reflection. -/
theorem segmentQuotientPairing_of_reverseMap
    (κ : ∀ n, CompactFactor F n) (hKernel : ReverseInducedKernelFor F P)
    {n d k : ℕ} {hd : 0 < d} {h : (k + 1) * d = n} {a : ℝ}
    {δ : Block F d} {J J' : Block F n}
    (hδ : δ.IsIrreducibleAdmissible ∧ ∃ x, IsDiscreteSeriesBlock P δ x)
    (hPair : HasBlockHermitianPairing δ δ)
    (hJ : IsSegmentQuotient J δ k hd h a)
    (hJ' : IsSegmentQuotient J' δ k hd h (-a - (k : ℝ)))
    (A : InducedMap (B := repeatedShape k d hd h) (fun _ => δ) (segmentExponents k a)
      (permutedBlocks (B := repeatedShape k d hd h) Fin.revPerm (fun _ => δ))
      (permutedParameter (B := repeatedShape k d hd h) Fin.revPerm (segmentExponents k a)))
    (hA : A.1 ≠ 0) :
    HasBlockHermitianPairing J J' := by
  let B := repeatedShape k d hd h
  let π : Blocks F B := fun _ => δ
  let s : Fin B.length → ℂ := segmentExponents k a
  let t : Fin B.length → ℂ := permutedParameter (B := B) Fin.revPerm s
  let s' : Fin B.length → ℂ := segmentExponents k (-a - k)
  let t' : Fin B.length → ℂ := permutedParameter (B := B) Fin.revPerm s'
  have hlen : B.length = k + 1 := rfl
  have hOppT : (fun i => -star (t i)) = s' := by
    funext i
    change -star (s (Fin.revPerm.symm i)) = s' i
    simp only [Fin.revPerm_symm]
    change -star (segmentExponents k a i.rev) = segmentExponents k (-a - k) i
    have hi : (i.rev : ℕ) + (i : ℕ) = k := by
      rw [Fin.val_rev]
      have := i.isLt
      change (i : ℕ) < k + 1 at this
      omega
    have hir := congrArg (fun m : ℕ => (m : ℝ)) hi
    push_cast at hir
    simp only [segmentExponents, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_neg]
    congr 1
    linarith
  have hOppS : (fun i => -star (t' i)) = s := by
    funext i
    have hi := congrFun hOppT (Fin.revPerm.symm i)
    change -star (s (Fin.revPerm.symm (Fin.revPerm.symm i))) = s' (Fin.revPerm.symm i) at hi
    change -star (s' (Fin.revPerm.symm i)) = s i
    rw [← hi]
    simp [Fin.revPerm_symm]
  have hOppT' : (fun i => -star (s' i)) = t := by
    funext i
    rw [← congrFun hOppT i]
    simp
  have hs (b : ℝ) : Antitone fun i : Fin B.length => (segmentExponents k b i).re := by
    intro i j hij
    simp only [segmentExponents, Complex.ofReal_re]
    exact sub_le_sub_left (Nat.cast_le.mpr hij) _
  have hPairV := exists_inducedHermitianPairing (κ n) π π (fun _ => hPair) t'
  have hPairW := exists_inducedHermitianPairing (κ n) π π (fun _ => hPair) s'
  rw [hOppS] at hPairV
  rw [hOppT'] at hPairW
  obtain ⟨QV, hVL, hVR, hVK, hVLie⟩ := hPairV
  obtain ⟨QW, _, hWR, hWK, hWLie⟩ := hPairW
  have hAdm := isAdmissibleGKModule_inducedRep (π := π) s (fun _ => hδ.1.2)
  change InducedMap π s π t at A
  change A.1 ≠ (0 : inducedKFinite π s →ₗ[ℂ] inducedKFinite π t) at hA
  obtain ⟨hAK, hAL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp A.2
  obtain ⟨S, hS, hSK, hSLie⟩ := exists_hermitianTranspose QV QW
    (kFiniteRep_isFiniteVector _ _) (kFiniteRep_isFiniteVector _ _) (kFiniteRep_isFiniteVector _ _)
    (kFiniteRep_continuous (inducedSpace π s) (fun _ hf => hf.1) _) hAdm hVL hVR hVK hWK
    hVLie hWLie A.1 hAK (fun X f => hAL (1 ⊗ₜ X) f)
  have hS0 : S ≠ 0 := by
    intro hz
    apply hA
    apply LinearMap.ext
    intro f
    rw [LinearMap.zero_apply]
    exact hWR _ fun g => (hS g f).symm.trans (by simp [hz])
  let Smap : InducedMap π s' π t' :=
    ⟨S, HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨hSK, hSLie⟩⟩
  obtain ⟨hJirr, q, hq, hqs⟩ := hJ
  obtain ⟨hJ'irr, q', hq', hq's⟩ := hJ'
  change inducedKFinite π s →ₗ[ℂ] J.KFinite at q
  change inducedKFinite π s' →ₗ[ℂ] J'.KFinite at q'
  change q ∈ HarishChandraPair.coefficientIntertwiners (inducedRep π s) (inducedLie π s)
    J.gkRep J.gkLie at hq
  change q' ∈ HarishChandraPair.coefficientIntertwiners (inducedRep π s') (inducedLie π s')
    J'.gkRep J'.gkLie at hq'
  change Function.Surjective q at hqs
  change Function.Surjective q' at hq's
  have hKerA : LinearMap.ker q = LinearMap.ker A.1 :=
    ker_quotient_eq_ker_reverse hKernel (fun _ => hδ) (hs a) A hA hJirr q hq hqs
  have hKerS : LinearMap.ker q' = LinearMap.ker S :=
    ker_quotient_eq_ker_reverse hKernel (fun _ => hδ) (hs (-a - k)) Smap hS0 hJ'irr q' hq' hq's
  obtain ⟨r, hr⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hqs)
  obtain ⟨r', hr'⟩ := q'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq's)
  let H : J.KFinite →ₗ⋆[ℂ] J'.KFinite →ₗ[ℂ] ℂ :=
    (((QW.compl₂ (A.1.comp r)).comp r').flip).compr₂ₛₗ (starLinearEquiv ℂ).toLinearMap
  have hH (f) (g) : H (q f) (q' g) = star (QW g (A.1 f)) := by
    have hAr : A.1 (r (q f)) = A.1 f := by
      rw [← LinearMap.sub_mem_ker_iff (f := A.1), ← hKerA, LinearMap.sub_mem_ker_iff]
      exact LinearMap.congr_fun hr (q f)
    have hSr : S (r' (q' g)) = S g := by
      rw [← LinearMap.sub_mem_ker_iff (f := S), ← hKerS, LinearMap.sub_mem_ker_iff]
      exact LinearMap.congr_fun hr' (q' g)
    change star (QW (r' (q' g)) (A.1 (r (q f)))) = _
    rw [hAr, ← hS (r' (q' g)) f, hSr, hS g f]
  obtain ⟨hqK, hqL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hq
  obtain ⟨hq'K, hq'L⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hq'
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨f, rfl⟩ := hqs v
    rw [← LinearMap.mem_ker, hKerA, LinearMap.mem_ker]
    exact hWR _ fun g => star_eq_zero.mp (by simpa only [hH] using hv (q' g))
  · intro w hw
    obtain ⟨g, rfl⟩ := hq's w
    rw [← LinearMap.mem_ker, hKerS, LinearMap.mem_ker]
    exact hVL _ fun f => by
      rw [hS]
      exact star_eq_zero.mp (by simpa only [hH] using hw (q f))
  · intro u v w
    obtain ⟨f, rfl⟩ := hqs v
    obtain ⟨g, rfl⟩ := hq's w
    rw [← hqK, ← hq'K, hH, hH, hAK u f, hWK]
  · intro X v w
    obtain ⟨f, rfl⟩ := hqs v
    obtain ⟨g, rfl⟩ := hq's w
    rw [← hqL, ← hq'L, hH, hH, hAL (1 ⊗ₜ X) f, ← star_add, add_comm, hWLie, star_zero]

end Langlands.NormalizedIntertwining.Archimedean
