import Langlands.Stabilization.Local.WeightedReal.ProjectedCorrection
import Langlands.LinearAlgebra.GMFamilyRootGeometry

/-! # Logarithmic membership and the real projected chamber formula -/

noncomputable section

open Classical Langlands.GMFamily Langlands.Stabilization.Local.Weighted
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a L K : Submodule ℝ E}

private lemma pull_restricted (h : L ≤ a) (β : E) :
    pullRoot a L (restrictedRoot L β) = paramProj a L (innerSL ℝ (restrictedRoot a β)) := by
  apply ContinuousLinearMap.ext
  intro H
  change ⟪restrictedRoot L β, L.orthogonalProjectionOnto H.val⟫ =
    ⟪restrictedRoot a β, a.orthogonalProjectionOnto (L.starProjection H.val)⟫
  let y : a := ⟨L.starProjection H.val, h (L.starProjection_apply_mem _)⟩
  have hy : a.orthogonalProjectionOnto (L.starProjection H.val) = y :=
    a.orthogonalProjectionOnto_mem_subspace_eq_self y
  rw [hy, inner_restrictedRoot_subtype, inner_restrictedRoot_subtype]
  rfl

private lemma pull_mem (hL : L ∈ leviSpaces R a) (h : L ≤ a) {α : L}
    (hα : α ∈ (restrictedRoots L R).erase 0) : pullRoot a L α ∈ projectedForms R a := by
  obtain ⟨hn, hα⟩ := Finset.mem_erase.mp hα
  apply Finset.mem_erase.mpr
  constructor
  · intro he
    have hz := DFunLike.congr_fun he (⟨α.val, h α.property⟩ : a)
    change ⟪α, L.orthogonalProjectionOnto α.val⟫ = 0 at hz
    rw [L.orthogonalProjectionOnto_mem_subspace_eq_self, inner_self_eq_zero] at hz
    exact hn hz
  · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
    exact Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_image.mpr ⟨restrictedRoot a β,
      Finset.mem_image.mpr ⟨β, hβ, rfl⟩, (pull_restricted h β).symm⟩⟩

private lemma base_pos (t : L → {s : ℝ // s ≠ 0}) {α : L}
    (hp : pullRoot a L α ∈ projectedForms R a) (H : regular R a) :
    0 < realRootBase R a L t H α := by
  have hx := mul_ne_zero (t α).property (H.property _ hp)
  apply abs_pos.mpr
  intro h
  have he := Real.exp_injective (sub_eq_zero.mp h)
  apply hx
  linarith

private lemma log_mem (t : L → {s : ℝ // s ≠ 0}) {α : L}
    (hp : pullRoot a L α ∈ projectedForms R a) :
    (fun H : regular R a => (Real.log (realRootBase R a L t H α) : ℂ)) ∈ logFunctions R a :=
  Algebra.subset_adjoin ⟨⟨pullRoot a L α, hp⟩, t α, rfl⟩

private lemma gram_mem (hL : L ∈ leviSpaces R a) (h : L ≤ a) (K : Submodule ℝ E)
    (q : L → ℝ) (t : L → {s : ℝ // s ≠ 0}) :
    projectedRootSum R a L K q t ∈ logFunctions R a := by
  let T := (restrictedRoots L (rootsAt R K)).erase 0
  let n := Module.finrank ℝ L - Module.finrank ℝ K
  let f (α : L) (H : regular R a) := ((q α * Real.log (realRootBase R a L t H α) / 2 : ℝ) : ℂ)
  have hf (α : L) (hα : α ∈ T) : f α ∈ logFunctions R a := by
    obtain ⟨hn, hr⟩ := Finset.mem_erase.mp hα
    obtain ⟨β, hβ, he⟩ := Finset.mem_image.mp hr
    have hα' : α ∈ (restrictedRoots L R).erase 0 :=
      Finset.mem_erase.mpr ⟨hn, Finset.mem_image.mpr ⟨β, (Finset.mem_filter.mp hβ).1, he⟩⟩
    have hlog := log_mem t (pull_mem hL h hα')
    convert (logFunctions R a).smul_mem hlog ((q α : ℂ) / 2) using 1
    funext H
    simp only [f, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  let w (B : Finset L) : ℂ := gramVolume (fun α : B => (α : L))
  have he : projectedRootSum R a L K q t =
      ∑ B ∈ T.powersetCard n, w B • (∏ α ∈ B, f α) := by
    funext H
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_apply]
    rfl
  rw [he]
  refine (logFunctions R a).sum_mem ?_
  intro B hB
  apply (logFunctions R a).smul_mem
  exact (logFunctions R a).prod_mem fun α hα => hf α ((Finset.mem_powersetCard.mp hB).1 hα)

private lemma roots_at_pairing {p : E} (hK : K = leviSpaceOf R p) :
    rootsAt R K = R.filter fun β => ⟪β, p⟫ = 0 := by
  ext β
  simp only [rootsAt, Finset.mem_filter]
  refine and_congr_right fun hβ => ⟨fun hz => ?_, restrictedRoot_eq_zero_of_pairing_eq_zero hK hβ⟩
  apply (restrictedRoot_eq_zero_iff_forall_inner K β).mp hz p
  rw [hK]
  exact (isRegular_leviSpaceOf p).1

private lemma inner_flat (hL : IsLeviSpace R L) (h : K ≤ L) :
    IsLeviSpace (rootsAt R K) L := by
  obtain ⟨p, hp⟩ := hL
  refine ⟨p, ?_⟩
  have hs : (rootsAt R K).filter (fun β => ⟪β, p⟫ = 0) = R.filter (fun β => ⟪β, p⟫ = 0) := by
    ext β
    simp only [rootsAt, Finset.mem_filter]
    refine ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1, ?_⟩, hh.2⟩⟩
    apply (restrictedRoot_eq_zero_iff_forall_inner K β).mpr
    exact fun x hx => (restrictedRoot_eq_zero_iff_forall_inner L β).mp
      (restrictedRoot_eq_zero_of_pairing_eq_zero hp hh.1 hh.2) x (h hx)
  rw [leviSpaceOf, hs]
  exact hp

private lemma chamber_eq (hR : IsRootSet R) (hL : IsLeviSpace R L) (hK : IsLeviSpace R K)
    (h : K ≤ L) (q : L → ℝ) (t : L → {s : ℝ // s ≠ 0})
    (hex : Expansions.RootExpansionStatement.{u}) :
    projectedCorrection R a L K q t = projectedRootSum R a L K q t := by
  obtain ⟨p, hp⟩ := hK
  have hr : IsRootSet (rootsAt R K) := by
    rw [roots_at_pairing hp, ← leviRoots_posSet_eq_filter hR]
    exact isRootSet_leviRoots_posSet hR p
  have hc : centralSpace (rootsAt R K) = K := by
    rw [roots_at_pairing hp]
    exact hp.symm
  funext H
  have he := hex (rootsAt R K) L hr (inner_flat hL h) q (realRootBase R a L t H)
  dsimp only at he
  rw [hc] at he
  exact he

theorem projectedCorrection_spec {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) :
    ProjectedCorrectionStatement R a := by
  intro hR ha L hL q t
  obtain ⟨h, hflat⟩ := (mem_leviSpaces_iff hR ha L).mp hL
  refine ⟨fun α hα => ⟨pull_mem hL h hα, base_pos t (pull_mem hL h hα)⟩, ?_, ?_⟩
  · funext H
    simp [projectedRootSum, Finset.powersetCard_zero, gramVolume, Matrix.det_isEmpty]
  · intro K hK hk
    exact ⟨gram_mem hL h K q t, chamber_eq hR hflat ((mem_leviSpaces_iff hR ha K).mp hK).2 hk q t⟩

end Langlands.Stabilization.Local.WeightedReal.LogGerms
