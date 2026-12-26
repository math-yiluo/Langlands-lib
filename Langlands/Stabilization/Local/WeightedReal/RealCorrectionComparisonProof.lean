import Langlands.Stabilization.Local.WeightedReal.RealCorrectionComparison
import Langlands.Stabilization.Local.WeightedReal.RootComparisonProof

/-! # Cancellation after restriction from geometric to twisted roots -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily
open Langlands.Stabilization.Local.Weighted SimultaneousTransfer
open scoped CategoryTheory.MonObj ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

section Inversion

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Finset V} {β δ : V}

private lemma not_higher_self (S : Finset V) (hb : β ≠ 0) : β ∉ higherMultiples S β := by
  intro h
  obtain ⟨_, n, hn, he⟩ := Finset.mem_filter.mp h
  have hs : ‖β‖ < ‖n • β‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
    exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hb) (by exact_mod_cast hn)
  exact hs.ne (congrArg norm he)

private lemma higher_lt (h0 : 0 ∉ S) (h : δ ∈ higherMultiples S β) :
    (higherMultiples S δ).card < (higherMultiples S β).card := by
  refine Finset.card_lt_card ⟨?_, fun hh =>
    not_higher_self S (show δ ≠ 0 from fun he => h0 (he ▸ (Finset.mem_filter.mp h).1)) (hh h)⟩
  intro x hx
  obtain ⟨_, n, hn, rfl⟩ := Finset.mem_filter.mp h
  obtain ⟨hxS, m, hm, rfl⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxS, m*n, one_lt_mul_of_lt_of_le hm hn.le, (mul_smul m n β).symm⟩

private lemma split_stable (h0 : 0 ∉ S) (c : V → V) (k : ℕ)
    (hb : β ∈ S) (hk : (higherMultiples S β).card < k) :
    splitRhoAux S c (k+1) β = splitRhoAux S c k β := by
  induction k generalizing β with
  | zero => omega
  | succ k ih =>
    conv => rhs; rw [splitRhoAux, ite_eq_left hb]
    rw [splitRhoAux, ite_eq_left hb]
    congr 1
    refine Finset.sum_congr rfl fun δ hδ => ih (Finset.mem_filter.mp hδ).1 ?_
    exact lt_of_lt_of_le (higher_lt h0 hδ) (Nat.le_of_lt_succ hk)

private lemma split_sum (h0 : 0 ∉ S) (c : V → V) (hb : β ∈ S) :
    ∑ δ ∈ positiveMultiples S β, splitRho S c δ = c β := by
  have hn := not_higher_self S (show β ≠ 0 from fun he => h0 (he ▸ hb))
  have ht : (higherMultiples S β).card < S.card :=
    Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => hn (h hb)⟩
  have hrec : splitRho S c β = c β - ∑ δ ∈ higherMultiples S β, splitRho S c δ := by
    unfold splitRho
    rw [← split_stable h0 c _ hb ht, splitRhoAux, ite_eq_left hb]
  have hset : positiveMultiples S β = insert β (higherMultiples S β) := by
    ext δ
    constructor
    · intro hδ
      obtain ⟨hr, n, hp, rfl⟩ := Finset.mem_filter.mp hδ
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with he|hl
      · rw [← he, Nat.succ_eq_add_one, zero_add, one_smul]
        exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr, n, hl, rfl⟩)
    · intro hδ
      rcases Finset.mem_insert.mp hδ with rfl|hδ
      · exact Finset.mem_filter.mpr ⟨hb, 1, by decide, (one_smul _ _).symm⟩
      obtain ⟨hr, n, hp, h⟩ := Finset.mem_filter.mp hδ
      exact Finset.mem_filter.mpr ⟨hr, n, Nat.zero_lt_of_lt hp, h⟩
  rw [hset, Finset.sum_insert hn, hrec, sub_add_cancel]

end Inversion

section Projection

variable {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
  {S J : Finset V} {T I : Finset W}

private lemma ray_iff (hT : IndivisibleSystem T I) {α : W} (ha : α ∈ I)
    (f : V →ₗ[ℝ] W) (hf : ∀ β ∈ S, f β ≠ 0 → f β ∈ T)
    {δ β : V} (hb : β ∈ S) (hd : δ ∈ positiveMultiples S β) :
    f δ ∈ positiveMultiples T α ↔ f β ∈ positiveMultiples T α := by
  obtain ⟨hr, n, hn, rfl⟩ := Finset.mem_filter.mp hd
  rw [map_nsmul]
  have extend (x : W) (hx : f β ∈ positiveMultiples T x) :
      n • f β ∈ positiveMultiples T x := by
    obtain ⟨ht, m, hm, he⟩ := Finset.mem_filter.mp hx
    have hnz : f β ≠ 0 := fun hz => hT.1 (hz ▸ ht)
    have ht' := hf _ hr (by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
      exact smul_ne_zero (by exact_mod_cast hn.ne') hnz)
    rw [map_nsmul] at ht'
    exact Finset.mem_filter.mpr ⟨ht', n*m, Nat.mul_pos hn hm, by rw [he, mul_smul]⟩
  refine ⟨fun h => ?_, extend α⟩
  have ht := (Finset.mem_filter.mp h).1
  have hβ : f β ∈ T := hf _ hb fun hz => hT.1 (by simpa [hz] using ht)
  obtain ⟨x, ⟨hx, hmx⟩, _⟩ := hT.2.2 _ hβ
  have he := (hT.2.2 _ ht).unique ⟨ha, h⟩ ⟨hx, extend x hmx⟩
  exact he.symm ▸ hmx

/-- A target ray selects a disjoint union of entire source rays, including
when the map kills roots or different source rays have the same image. -/
private lemma projected_ray_sum [DecidableEq W]
    (hS : IndivisibleSystem S J) (hT : IndivisibleSystem T I)
    (f : V →ₗ[ℝ] W) (hf : ∀ β ∈ S, f β ≠ 0 → f β ∈ T)
    (x c : V → V) (hc : ∀ β ∈ J, ∑ δ ∈ positiveMultiples S β, x δ = c β)
    {α : W} (ha : α ∈ I) :
    ∑ ε ∈ positiveMultiples T α, ∑ δ ∈ S with f δ = ε, f (x δ) =
    ∑ ε ∈ positiveMultiples T α, ∑ β ∈ J with f β = ε, f (c β) := by
  let K := J.filter fun β => f β ∈ positiveMultiples T α
  have he : (S.filter fun δ => f δ ∈ positiveMultiples T α) =
      K.biUnion (positiveMultiples S) := by
    ext δ
    constructor
    · intro hδ
      obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hδ
      obtain ⟨β, ⟨hb, hd⟩, _⟩ := hS.2.2 _ hr
      exact Finset.mem_biUnion.mpr ⟨β, Finset.mem_filter.mpr
        ⟨hb, (ray_iff hT ha f hf (hS.2.1 hb) hd).mp hm⟩, hd⟩
    · intro hδ
      obtain ⟨β, hk, hd⟩ := Finset.mem_biUnion.mp hδ
      obtain ⟨hb, hm⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,
        (ray_iff hT ha f hf (hS.2.1 hb) hd).mpr hm⟩
  have hK : K ⊆ J := Finset.filter_subset _ _
  rw [Finset.sum_fiberwise_eq_sum_filter S (positiveMultiples T α) f (fun δ => f (x δ)),
    Finset.sum_fiberwise_eq_sum_filter J (positiveMultiples T α) f (fun β => f (c β)), he,
    Finset.sum_biUnion (multiples_disjoint hS hK)]
  exact Finset.sum_congr rfl fun β hb => by rw [← map_sum, hc β (hK hb)]

end Projection

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} {p : rationalPoints M}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} (C : RealCorrection D p R a)

private lemma real_ray (hg : IndivisibleSystem C.roots (indivisibleRoots C.roots))
    (hr : IndivisibleSystem C.realRoots (indivisibleRoots C.realRoots))
    (β : C.B) (hb : β ∈ indivisibleRoots C.realRoots) :
    ∑ δ ∈ positiveMultiples C.realRoots β, C.modifiedVector δ = C.arthurVector β := by
  exact projected_ray_sum hg hr C.B.orthogonalProjectionOnto.toLinearMap
    (fun δ hd hn => Finset.mem_erase.mpr ⟨hn, Finset.mem_image.mpr ⟨δ, hd, rfl⟩⟩)
    (splitRho C.roots C.leading) C.leading
    (fun _ he => split_sum C.nonzero C.leading (hg.2.1 he)) hb

private def projectTwisted : C.B →ₗ[ℝ] a :=
  C.coord.symm.toLinearEquiv.toLinearMap.comp C.b.orthogonalProjectionOnto.toLinearMap

private lemma descend_eq (S : Finset C.B) (x : C.B → C.B) (ε : a) :
    C.descendVector S x ε =
      ∑ δ ∈ S with projectTwisted C δ = ε, projectTwisted C (x δ) := by
  unfold RealCorrection.descendVector projectedRho
  rw [map_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext δ
  simp only [Finset.mem_filter]
  rw [← C.coord.symm.injective.eq_iff (a := restrictedRoot C.b δ), C.coord.symm_apply_apply]
  rfl

private lemma twisted_ray (hr : IndivisibleSystem C.realRoots (indivisibleRoots C.realRoots))
    {I : Finset a} (ht : IndivisibleSystem ((restrictedRoots a R).erase 0) I)
    (hreal : ∀ β ∈ indivisibleRoots C.realRoots,
      ∑ δ ∈ positiveMultiples C.realRoots β, C.modifiedVector δ = C.arthurVector β)
    (α : a) (ha : α ∈ I) :
    ∑ δ ∈ positiveMultiples ((restrictedRoots a R).erase 0) α, (C.modified - C.original) δ = 0 := by
  have hf (β : C.B) (hb : β ∈ C.realRoots) (hn : projectTwisted C β ≠ 0) :
      projectTwisted C β ∈ (restrictedRoots a R).erase 0 := by
    refine Finset.mem_erase.mpr ⟨hn, C.restrict β (Finset.mem_of_mem_erase hb) ?_⟩
    change C.coord.symm (restrictedRoot C.b β) ≠ 0 at hn
    exact fun h => hn (by rw [h, map_zero])
  simp only [Pi.sub_apply, RealCorrection.modified, RealCorrection.original, descend_eq,
    Finset.sum_sub_distrib, sub_eq_zero]
  exact projected_ray_sum hr ht (projectTwisted C) hf C.modifiedVector C.arthurVector hreal ha

private lemma family_eq (H : a) :
    C.mwFamily H = familyMul a
      (correctionFamily a (C.modified - C.original) (expRootBase H)) (C.arthurFamily H) := by
  funext S Λ
  unfold RealCorrection.mwFamily RealCorrection.arthurFamily familyMul correctionFamily
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  unfold rootCorrection
  rw [Pi.sub_apply, map_sub, Complex.ofReal_sub, sub_mul, ← Complex.exp_add, sub_add_cancel]

/-- MW II.1.5 in real logarithmic coordinates, with both projections of the
rank-one vectors and every finite spectral face sum. -/
theorem realCorrectionComparison : RealCorrectionComparisonStatement C := by
  unfold RealCorrectionComparisonStatement
  intro T I hg hr ht d c r
  have hreal := real_ray C hg hr
  have hd := twisted_ray C hr ht hreal
  obtain ⟨hne, _, hs, hlim⟩ := rootComparison R a I d ht hd
  exact ⟨hreal, hd, family_eq C, fun S hS => ⟨(hs S hS).1, (hs S hS).2.1⟩, hne, hlim⟩

end Langlands.Stabilization.Local.WeightedReal
