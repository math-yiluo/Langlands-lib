import Langlands.Stabilization.Local.WeightedReal.RealLeviCorrection
import Langlands.Stabilization.Local.WeightedReal.RealCorrectionComparisonProof
import Langlands.Stabilization.Local.WeightedReal.SpectralVariationProof
import Langlands.LinearAlgebra.GMFamilyChamberFaces
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies

/-! # Spectral limits for the two real correction products and their comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily
open Langlands.Stabilization.Local.Weighted SimultaneousTransfer
open Langlands.Endoscopy.Weighted
open scoped CategoryTheory.MonObj ContDiff Topology RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

section Lines

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Finset V} {x : V → V}

/-- Test membership in the root line by all subspaces containing the root. -/
private lemma split_line (hx : ∀ β ∈ S, ∀ P : Submodule ℝ V, β ∈ P → x β ∈ P)
    (k : ℕ) (β : V) (P : Submodule ℝ V) (hb : β ∈ P) :
    splitRhoAux S x k β ∈ P := by
  induction k generalizing β with
  | zero => exact P.zero_mem
  | succ k ih =>
    rw [splitRhoAux]
    split
    · rename_i hr
      refine P.sub_mem (hx β hr P hb) (P.sum_mem fun δ hd => ?_)
      obtain ⟨_, n, _, rfl⟩ := Finset.mem_filter.mp hd
      exact ih _ (P.toAddSubmonoid.nsmul_mem hb n)
    · exact P.zero_mem

private lemma projected_line [FiniteDimensional ℝ V] (a : Submodule ℝ V)
    (hx : ∀ β ∈ S, ∀ P : Submodule ℝ V, β ∈ P → x β ∈ P)
    (δ : a) (P : Submodule ℝ a) (hd : δ ∈ P) : projectedRho a S x δ ∈ P := by
  refine P.sum_mem fun β hb => ?_
  obtain ⟨hr, rfl⟩ := Finset.mem_filter.mp hb
  exact hx β hr (P.comap a.orthogonalProjectionOnto.toLinearMap) hd

end Lines

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

section RankOne

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} {p : rationalPoints M} (C : RealCorrection D p R a)

private lemma leading_line (h : ∀ β : C.roots, ∃ t : ℝ, (C.tests β).coroot = t • β.val)
    (β : C.F) (hb : β ∈ C.roots) (P : Submodule ℝ C.F) (hp : β ∈ P) : C.leading β ∈ P := by
  obtain ⟨t, he⟩ := h ⟨β, hb⟩
  unfold RealCorrection.leading rankOneLeading
  rw [dite_eq_left hb]
  exact P.smul_mem _ (he.symm ▸ P.smul_mem t hp)

private lemma descend_line (S : Finset C.B) (x : C.B → C.B)
    (hx : ∀ β ∈ S, ∀ P : Submodule ℝ C.B, β ∈ P → x β ∈ P)
    (α : a) (P : Submodule ℝ a) (ha : α ∈ P) : C.descendVector S x α ∈ P := by
  apply projected_line C.b hx (C.coord α) (P.comap C.coord.symm.toLinearEquiv.toLinearMap)
  change C.coord.symm (C.coord α) ∈ P
  rwa [C.coord.symm_apply_apply]

private lemma correction_lines
    (h : ∀ β : C.roots, ∃ t : ℝ, (C.tests β).coroot = t • β.val)
    (ρ : a → a) (hρ : ρ = C.original ∨ ρ = C.modified ∨ ρ = C.modified - C.original)
    (α : a) (P : Submodule ℝ a) (ha : α ∈ P) : ρ α ∈ P := by
  have h₁ : C.original α ∈ P := by
    refine descend_line C _ C.arthurVector ?_ α P ha
    intro β _ Q hb
    refine Q.sum_mem fun δ hd => ?_
    obtain ⟨_, n, _, rfl⟩ := Finset.mem_filter.mp hd
    exact projected_line C.B (S := indivisibleRoots C.roots) (x := C.leading)
      (fun z hz => leading_line C h z (Finset.mem_filter.mp hz).1)
      _ Q (Q.toAddSubmonoid.nsmul_mem hb n)
  have h₂ : C.modified α ∈ P :=
    descend_line C _ C.modifiedVector
      (fun β _ => projected_line C.B (S := C.roots) (x := splitRho C.roots C.leading)
        (fun z _ => split_line (leading_line C h) _ z) β) α P ha
  rcases hρ with rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact P.sub_mem h₂ h₁

end RankOne

private lemma spectral_family (R : Finset E) (ρ : a → a)
    (hρ : ∀ α, ∀ P : Submodule ℝ a, α ∈ P → ρ α ∈ P) (b : a → ℝ) :
    IsFamily R a (correctionFamily a ρ b) := by
  constructor
  · intro S _
    unfold correctionFamily
    apply contDiff_prod
    intro α _
    unfold rootCorrection
    apply ContDiff.cexp
    apply ContDiff.mul _ contDiff_const
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_id.clm_apply contDiff_const) :
        ContDiff ℝ ∞ (fun Λ : StrongDual ℝ a => (2 : ℝ)⁻¹ * Λ (ρ α)))
  intro S hs U hu v hv Λ hΛ
  have he {β : E} (hr : β ∈ R) (hd : ¬(β ∈ S ↔ β ∈ U)) :
      rootCorrection a ρ b (restrictedRoot a β) ((2 : ℝ)⁻¹ • Λ) = 1 := by
    obtain ⟨t, ht⟩ := Classical.not_forall_not.mp (fun h => hd (hv.2.2 β hr h))
    have hzero : Λ (ρ (restrictedRoot a β)) = 0 := by
      apply hρ _ (LinearMap.ker Λ.toLinearMap)
      rw [ht]
      exact Submodule.smul_mem _ t (show v ∈ LinearMap.ker Λ.toLinearMap from hΛ)
    simp [rootCorrection, hzero]
  unfold correctionFamily
  refine Finset.prod_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · intro α hα hn
    obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp hα
    exact he (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hb)
      fun hh => hn (Finset.mem_image.mpr ⟨β, hh.mp hb, rfl⟩)
  · intro α hα hn
    obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp hα
    exact he (Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1 hb)
      fun hh => hn (Finset.mem_image.mpr ⟨β, hh.mpr hb, rfl⟩)

private lemma levi_roots_at (R : Finset E) (q : E) :
    (R.filter fun β => restrictedRoot (leviSpaceOf R q) β = 0) =
      R.filter fun β => ⟪β, q⟫ = 0 := by
  refine Finset.filter_congr fun β hb => ⟨fun h => ?_,
    restrictedRoot_eq_zero_of_pairing_eq_zero rfl hb⟩
  exact (restrictedRoot_eq_zero_iff_forall_inner _ _).mp h q (isRegular_leviSpaceOf q).1

private lemma levi_chamber (R : Finset E) (q : a) (x : E) :
    restrictedRoots a (posSet (R.filter fun β => ⟪β, (q : E)⟫ = 0) x) =
      (restrictedRoots a (posSet R x)).filter fun δ => ⟪δ, q⟫ = 0 := by
  ext δ
  constructor
  · intro hd
    obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hb
    obtain ⟨hr, hq⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨β, Finset.mem_filter.mpr ⟨hr, hp⟩, rfl⟩,
      by rwa [inner_restrictedRoot_subtype]⟩
  · intro hd
    obtain ⟨hm, hq⟩ := Finset.mem_filter.mp hd
    obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hb
    rw [inner_restrictedRoot_subtype] at hq
    exact Finset.mem_image.mpr
      ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr, hq⟩, hp⟩, rfl⟩

omit [FiniteDimensional ℝ E] in
private lemma filter_blocks {T J : Finset a} (q : a) :
    ((J.biUnion (positiveMultiples T)).filter fun δ => ⟪δ, q⟫ = 0) =
      (J.filter fun α => ⟪α, q⟫ = 0).biUnion (positiveMultiples T) := by
  have he (δ α : a) (h : δ ∈ positiveMultiples T α) : ⟪δ, q⟫ = 0 ↔ ⟪α, q⟫ = 0 := by
    obtain ⟨_, n, hn, rfl⟩ := Finset.mem_filter.mp h
    rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left, mul_eq_zero]
    exact or_iff_right (by exact_mod_cast hn.ne')
  ext δ
  constructor
  · intro h
    obtain ⟨hm, hz⟩ := Finset.mem_filter.mp h
    obtain ⟨α, hj, hd⟩ := Finset.mem_biUnion.mp hm
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hj, (he _ _ hd).mp hz⟩, hd⟩
  · intro h
    obtain ⟨α, hj, hd⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hj, hz⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨α, hj, hd⟩, (he _ _ hd).mpr hz⟩

private lemma levi_residual {I : Finset a}
    (hi : IndivisibleSystem ((restrictedRoots a R).erase 0) I) {d : a → a}
    (hd : ∀ α ∈ I, ∑ δ ∈ positiveMultiples ((restrictedRoots a R).erase 0) α, d δ = 0)
    (q : a) {H : a} (hh : H ∈ regularHeights ((restrictedRoots a R).erase 0)) :
    leviCorrection R a (leviSpaceOf R q) (correctionFamily a d (expRootBase H)) =
      leviCorrection R a (leviSpaceOf R q) (correctionFamily a d (residualBase I H)) := by
  unfold leviCorrection
  rw [levi_roots_at]
  unfold familyZeroValue
  congr 1
  funext Λ
  unfold cM
  refine Finset.sum_congr rfl fun S hs => ?_
  obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hs
  let y : a := ⟨x, hx.1⟩
  have he := restrictedRoots_multiples hi y
  let J := (I.filter fun α => 0 < ⟪α, y⟫).filter fun α => ⟪α, q⟫ = 0
  have hj : J ⊆ I := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hdis := multiples_disjoint hi hj
  apply congrArg (· * _)
  unfold correctionFamily
  rw [levi_chamber R q x, he, filter_blocks, Finset.prod_biUnion hdis, Finset.prod_biUnion hdis]
  exact Finset.prod_congr rfl fun α hα => cancel_multiple_factors hi d (hj hα) (hd α (hj hα)) hh _

private lemma spectral_limit {c : Finset E → StrongDual ℝ a → ℂ}
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hc : IsFamily R a c) :
    Tendsto (cM R a c) (𝓝[weightRegular R a] 0) (𝓝 (familyZeroValue R a c)) := by
  obtain ⟨_, g, _, hg⟩ := smooth_cM_zero hR ha
    (c := fun _ : ℝ => c) (fun S hs => (hc.1 S hs).comp contDiff_snd)
  rw [(hg 0 hc).2]
  exact (hg 0 hc).1

end Langlands.Stabilization.Local.WeightedReal

namespace Langlands.Stabilization.Local.WeightedReal

/-- Spectral regularity and the smooth comparison value for every Levi
appearing in the real perturbation sum, with the binders in the order of
`RealLeviCorrectionStatement`. -/
theorem realLeviCorrection
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} {p : rationalPoints M}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (C : RealCorrection D p R a) :
    RealLeviCorrectionStatement C := by
  unfold RealLeviCorrectionStatement
  intro T I hR ha hline hg hr hi d c r L hL
  obtain ⟨x, hx, rfl⟩ := (mem_leviSpaces_iff_exists_point hR ha).mp hL
  intro U l
  let q : a := ⟨x, hx⟩
  have hQ : posSet R x ∈ faces R a := mem_faces_iff.mpr ⟨x, hx, rfl⟩
  have hu : U = leviRoots R (posSet R x) := by
    rw [leviRoots_posSet_eq_filter hR]
    exact levi_roots_at R x
  have hU : IsRootSet U := hu.symm ▸ isRootSet_leviRoots hR hQ
  have hA : IsLeviSpace U a := hu.symm ▸ isLeviSpace_leviRoots_of_mem_faces hR ha hQ
  have hd := (realCorrectionComparison C hg hr hi).2.1
  obtain ⟨hne, g, hs, hv⟩ := smooth_cM_zero hU hA (c := r)
    (fun S _ => residualProduct_smooth a I d S)
  have hsm : ContDiff ℝ ∞ (fun H => leviCorrection R a (leviSpaceOf R x) (r H)) := by
    have he : (fun H => leviCorrection R a (leviSpaceOf R x) (r H)) = g := by
      funext H
      exact (hv H (spectral_family U d
        (correction_lines C hline d (Or.inr (Or.inr rfl))) (residualBase I H))).2
    exact he.symm ▸ hs
  have he (H) (hh : H ∈ regularHeights T) :
      leviCorrection R a (leviSpaceOf R x) (c H) =
        leviCorrection R a (leviSpaceOf R x) (r H) :=
    levi_residual hi hd q hh
  refine ⟨hne, ?_, hsm, he, ?_⟩
  · intro ρ hρ b
    have hf := spectral_family U ρ (correction_lines C hline ρ hρ) b
    exact ⟨hf, spectral_limit hU hA hf⟩
  · refine (hsm.continuous.continuousWithinAt (x := 0) (s := regularHeights T)).tendsto.congr' ?_
    exact eventually_mem_nhdsWithin.mono fun H hh => (he H hh).symm

end Langlands.Stabilization.Local.WeightedReal
