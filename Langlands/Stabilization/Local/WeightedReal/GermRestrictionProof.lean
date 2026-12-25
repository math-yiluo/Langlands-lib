import Langlands.Stabilization.Local.WeightedReal.GermRestriction
import Langlands.Stabilization.Local.WeightedReal.GermEvaluationProof
import Langlands.LinearAlgebra.GMFamilyLeviRootBasis
import Langlands.LinearAlgebra.GMFamilyRootGeometry

/-! # Central translation, restriction and comparison of lifts

This file proves `GermRestrictionStatement` (Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, V.6.1–6.2). The last clause combines
`germEvaluation` for the root subsystem with the theorem `logProduct` on the ambient
regular set. -/

noncomputable section

open Classical Filter Langlands.GMFamily Asymptotics
open scoped RealInnerProductSpace TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T R : Finset E} {a : Submodule ℝ E}

private lemma central_form (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {x : a} (hx : x.val ∈ centralSpace R) (α : StrongDual ℝ a) (hα : α ∈ projectedForms R a) :
    α x = 0 := by
  obtain ⟨L, hL, hα⟩ := Finset.mem_biUnion.mp (Finset.mem_erase.mp hα).2
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hβ
  have hxL := centralSpace_le_of_isLeviSpace ((mem_leviSpaces_iff hR ha L).mp hL).2 hx
  have he : L.starProjection x.val = x.val :=
    L.eq_starProjection_of_mem_orthogonal hxL (by simp)
  change ⟪restrictedRoot a γ, a.orthogonalProjectionOnto (L.starProjection x.val)⟫ = 0
  rw [he, a.orthogonalProjectionOnto_mem_subspace_eq_self, inner_restrictedRoot_subtype]
  exact mem_centralSpace_iff.mp hx γ hγ

private lemma central_translation (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (H : regular R a) (Y : a) (h : (Y - H.val).val ∈ centralSpace R) :
    ∃ hY : Y ∈ regular R a, ∀ u : logFunctions R a, u.val ⟨Y, hY⟩ = u.val H := by
  have he (α : StrongDual ℝ a) (hα : α ∈ projectedForms R a) : α Y = α H.val := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact central_form hR ha h α hα
  have hY : Y ∈ regular R a := fun α hα => (he α hα).symm ▸ H.property α hα
  refine ⟨hY, ?_⟩
  rintro ⟨u, hu⟩
  change u ⟨Y, hY⟩ = u H
  change u ∈ Algebra.adjoin ℂ {w | ∃ α r, w = factor R a α r} at hu
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨α, r, rfl⟩ := hu
    simp only [factor, he α.val α.property]
  | algebraMap z => rfl
  | add u v _ _ hu hv => rw [Pi.add_apply, Pi.add_apply, hu, hv]
  | mul u v _ _ hu hv => rw [Pi.mul_apply, Pi.mul_apply, hu, hv]

private lemma ambient_flat (h : T ⊆ R) {L : Submodule ℝ E} (hL : IsLeviSpace T L) :
    IsLeviSpace R L := by
  obtain ⟨p, hp⟩ := exists_isRegular R L
  have hpT : IsRegular T L p := ⟨hp.1, fun α hα => hp.2 α (h hα)⟩
  have he := hL.eq_leviSpaceOf_of_regular hpT
  refine ⟨p, le_antisymm ?_ ?_⟩
  · intro y hy
    refine mem_leviSpaceOf_iff.mpr fun α hα hz => ?_
    have ha : restrictedRoot L α = 0 := by_contra fun hn => hp.2 α hα hn hz
    exact (restrictedRoot_eq_zero_iff_forall_inner L α).mp ha y hy
  · intro y hy
    rw [he]
    exact mem_leviSpaceOf_iff.mpr fun α hα hz => mem_leviSpaceOf_iff.mp hy α (h hα) hz

private lemma forms_subset (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (h : T ⊆ R) (hT : IsRootSet T) (haT : IsLeviSpace T a) :
    projectedForms T a ⊆ projectedForms R a := by
  intro α hα
  obtain ⟨hne, hα⟩ := Finset.mem_erase.mp hα
  obtain ⟨L, hL, hα⟩ := Finset.mem_biUnion.mp hα
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hl, hflat⟩ := (mem_leviSpaces_iff hT haT L).mp hL
  have hm := (mem_leviSpaces_iff hR ha L).mpr ⟨hl, ambient_flat h hflat⟩
  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_biUnion.mpr ⟨L, hm,
    Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨γ, h hγ, rfl⟩, rfl⟩⟩⟩

variable (h : projectedForms T a ⊆ projectedForms R a)

private lemma val_restrict (H : regular R a) : (restrictRegular h H).val = H.val := by
  unfold restrictRegular
  rfl

private lemma restrict_approach (c : ℝ) :
    Tendsto (restrictRegular h) (approach R a c) (approach T a c) := by
  have hc : cone R a c ⊆ cone T a c := fun _ hx α hα => hx α (h hα)
  apply tendsto_comap_iff.mpr
  simp only [Function.comp_def, val_restrict]
  exact tendsto_comap.mono_right (nhdsWithin_mono _ hc)

private lemma restrict_log (u : logFunctions T a) :
    u.val ∘ restrictRegular h ∈ logFunctions R a := by
  obtain ⟨u, hu⟩ := u
  change u ∘ restrictRegular h ∈ logFunctions R a
  change u ∈ Algebra.adjoin ℂ {w | ∃ α r, w = factor T a α r} at hu
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨α, r, rfl⟩ := hu
    refine Algebra.subset_adjoin ⟨⟨α.val, h α.property⟩, r, ?_⟩
    funext H
    simp only [Function.comp_apply, factor, val_restrict]
  | algebraMap z =>
    change (fun _ : regular R a => z) ∈ logFunctions R a
    exact (logFunctions R a).algebraMap_mem z
  | add u v _ _ hu hv =>
    rw [Pi.add_comp]
    exact (logFunctions R a).add_mem hu hv
  | mul u v _ _ hu hv =>
    rw [Pi.mul_comp]
    exact (logFunctions R a).mul_mem hu hv

private lemma restrict_weak (u : regular T a → ℂ) (hu : WeaklyZero T a u) :
    WeaklyZero R a (u ∘ restrictRegular h) := by
  obtain ⟨s, hs, hu⟩ := hu
  refine ⟨s, hs, fun c hc => ?_⟩
  simpa only [Function.comp_def, val_restrict] using
    (hu c hc).comp_tendsto (restrict_approach h c)

private lemma weak_product {w f : regular R a → ℂ} (hw : WeaklyZero R a w)
    (hf : ∃ v : logFunctions R a, WeaklyEquivalent R a f v.val) : WeaklyZero R a (w * f) := by
  obtain ⟨v, hv⟩ := hf
  have hm : WeaklyZero R a (w * (f - v.val)) := by
    obtain ⟨s, hs, hw⟩ := hw
    obtain ⟨t, ht, hv⟩ := hv
    refine ⟨s + t, add_pos hs ht, fun c hc => ?_⟩
    apply ((hw c hc).mul (hv c hc)).trans_le
    intro H
    rw [← Real.rpow_add' (norm_nonneg H.val) (add_pos hs ht).ne']
  rw [mul_sub] at hm
  simpa only [sub_add_cancel] using hm.add (logProduct R a w v hw)

private lemma weak_test {D : Type v} [AddCommGroup D] [Module ℂ D]
    (A : regular R a → D →ₗ[ℂ] ℂ)
    (hA : ∀ d : D, ∃ v : logFunctions R a, WeaklyEquivalent R a (fun H => A H d) v.val)
    {w : regular T a → D} (hw : w ∈ weakVectorErrors T a D) :
    WeaklyZero R a (fun H => A H (w (restrictRegular h H))) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, d, rfl⟩ := hw
    simp only [map_smul, smul_eq_mul]
    exact weak_product (restrict_weak h v.val.val v.property) (hA d)
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact ⟨1, one_pos, fun _ _ => isBigO_zero _ _⟩
  | add w u _ _ hw hu =>
    simp only [Pi.add_apply, map_add]
    exact hw.add hu
  | smul c w _ hw =>
    simp only [Pi.smul_apply, map_smul]
    obtain ⟨s, hs, hw⟩ := hw
    exact ⟨s, hs, fun b hb => (hw b hb).const_smul_left c⟩

/-- MW V.6.1–6.2: central translation invariance of logarithmic functions, inclusion of
projected forms for a root subsystem with the same Levi space, and the restriction laws,
including independence of the subsystem lift up to weak equivalence under linear
functionals with scalar logarithmic expansions. -/
theorem germRestriction {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) : GermRestrictionStatement.{u,v} R a := by
  intro hR ha
  refine ⟨central_translation hR ha, fun T hTR hT haT =>
    ⟨forms_subset hR ha hTR hT haT, fun h =>
      ⟨restrict_approach h, restrict_log h, restrict_weak h, ?_⟩⟩⟩
  intro D _ _ z z' hz A hA
  have he := weak_test h A hA (((germEvaluation T a D).2 z z' hz).1)
  simp only [map_sub] at he
  exact he

end Langlands.Stabilization.Local.WeightedReal.LogGerms
