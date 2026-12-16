import Langlands.Representation.RealReductive.VoganLieSymmetric

/-! # The opposite Borel extended by the negative grading spaces -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra Langlands.Algebra.LieWeightProjection
universe q u i
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ Q} {j : Q →ₗ⁅ℂ⁆ L} {B : WeightBasis H} {J : Type i} {Y X : H}

/-- `Y` specifies a chamber of the smaller algebra whose closure contains `X`,
using real parts of all weights. -/
structure GradingChamber (B : WeightBasis H) (Y X : H) : Prop where
  regular : IsRealRegular H Y
  negative : ∀ a, (B.w a X).re < 0 → (B.w a Y).re < 0
  nonpos : ∀ a, (B.w a Y).re ≤ 0 → (B.w a X).re ≤ 0

theorem GradingChamber.zero (C : GradingChamber B Y X) (a : Fin B.n)
    (ha : (B.w a Y).re = 0) : B.w a = 0 := by
  apply LinearMap.coe_injective
  by_contra hn
  exact (B.isRealRegular_iff Y).mp C.regular a hn ha

namespace SymmetricWeightBasis
variable (S : SymmetricWeightBasis j B J)
local notation "I" => Fin B.n ⊕ J

/-- Keep the nonpositive part for `Y` on the left and the strictly negative
part for `X` on the right. -/
def selected (Y X : H) : Set I :=
  {a | Sum.elim (fun i => (B.w i Y).re ≤ 0) (fun i => (S.w i X).re < 0) a}

variable (C : GradingChamber B Y X)

private theorem nonpos_of_selected (a : I) (ha : a ∈ S.selected Y X)
    (h : ∀ i, (B.w i Y).re ≤ 0 → (B.w i X).re ≤ 0) : (S.weight a X).re ≤ 0 := by
  cases a with
  | inl i => exact h i ha
  | inr i => exact le_of_lt (show (S.w i X).re < 0 from ha)

include C in
private theorem selected_of_negative (a : I) (ha : (S.weight a X).re < 0) :
    a ∈ S.selected Y X ∧ S.weight a ≠ 0 := by
  refine ⟨?_,fun he => by simp [he] at ha⟩
  cases a with
  | inl i => exact (C.negative i ha).le
  | inr i => exact ha

include C in
private theorem bracket_selected (a c k : I) (ha : a ∈ S.selected Y X) (hc : c ∈ S.selected Y X)
    (hk : S.b.coord k ⁅S.b a,S.b c⁆ ≠ 0) : k ∈ S.selected Y X ∧ S.weight k ≠ 0 := by
  have hw := S.bracket_weight a c k hk
  by_cases hn : (S.weight k X).re < 0
  · exact S.selected_of_negative C k hn
  have hax := S.nonpos_of_selected a ha C.nonpos
  have hcx := S.nonpos_of_selected c hc C.nonpos
  rw [hw,Complex.add_re] at hn
  cases a with
  | inr a => exact (hn (add_neg_of_neg_of_nonpos ha hcx)).elim
  | inl a =>
    cases c with
    | inr c => exact (hn (add_neg_of_nonpos_of_neg hax hc)).elim
    | inl c =>
      change (B.w a Y).re ≤ 0 at ha
      change (B.w c Y).re ≤ 0 at hc
      rw [S.left,S.left,← LieHom.map_lie] at hk
      cases k with
      | inr k => exact (hk (S.coord_right_image _ _)).elim
      | inl k =>
        have hsum : (B.w k Y).re = (B.w a Y).re + (B.w c Y).re :=
          (congrArg Complex.re (hw Y)).trans (Complex.add_re _ _)
        refine ⟨show (B.w k Y).re ≤ 0 by rw [hsum]; exact add_nonpos ha hc,?_⟩
        change B.w k ≠ 0
        intro he
        rw [he,LinearMap.zero_apply,Complex.zero_re] at hsum
        let u : H := ⟨B.b a,S.zero_mem a (C.zero a (by linarith))⟩
        let v : H := ⟨B.b c,S.zero_mem c (C.zero c (by linarith))⟩
        have hb : ⁅B.b a,B.b c⁆ = 0 := congrArg Subtype.val (S.split.isLieAbelian.1 u v)
        exact hk (by rw [hb,map_zero,map_zero])

include C in
theorem bracket_span {x z : L} (hx : x ∈ Submodule.span ℂ (S.b '' S.selected Y X))
    (hz : z ∈ Submodule.span ℂ (S.b '' S.selected Y X)) :
    ⁅x,z⁆ ∈ Submodule.span ℂ (S.b '' S.selected Y X) ∧ S.proj ⁅x,z⁆ = 0 := by
  induction hx, hz using Submodule.span_induction₂ with
  | mem_mem x z hx hz =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨c,hc,rfl⟩ := hz
    have h (k : I) (hk : k ∈ (S.b.repr ⁅S.b a,S.b c⁆).support) :=
      S.bracket_selected C a c k ha hc (Finsupp.mem_support_iff.mp hk)
    refine ⟨S.b.mem_span_image.mpr fun k hk => (h k hk).1,?_⟩
    rw [← S.b.linearCombination_repr ⁅S.b a,S.b c⁆,Finsupp.linearCombination_apply,
      Finsupp.sum,map_sum]
    exact Finset.sum_eq_zero fun k hk => by rw [map_smul,S.proj_ne_zero_weight k (h k hk).2,smul_zero]
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ hx hz =>
    rw [add_lie,map_add,hx.2,hz.2,zero_add]
    exact ⟨Submodule.add_mem _ hx.1 hz.1,rfl⟩
  | add_right _ _ _ _ _ _ hx hz =>
    rw [lie_add,map_add,hx.2,hz.2,zero_add]
    exact ⟨Submodule.add_mem _ hx.1 hz.1,rfl⟩
  | smul_left _ _ _ _ _ hx =>
    rw [smul_lie,map_smul,hx.2,smul_zero]
    exact ⟨Submodule.smul_mem _ _ hx.1,rfl⟩
  | smul_right _ _ _ _ _ hx =>
    rw [lie_smul,map_smul,hx.2,smul_zero]
    exact ⟨Submodule.smul_mem _ _ hx.1,rfl⟩

/-- The smaller opposite Borel enlarged by all negative complementary weights. -/
def negativeAlgebra (C : GradingChamber B Y X) : LieSubalgebra ℂ L where
  toSubmodule := Submodule.span ℂ (S.b '' S.selected Y X)
  lie_mem' hx hz := (S.bracket_span C hx hz).1

theorem mem_negativeAlgebra (x : L) :
    x ∈ S.negativeAlgebra C ↔ ∀ a, S.b.coord a x ≠ 0 → a ∈ S.selected Y X := by
  change x ∈ Submodule.span ℂ (S.b '' S.selected Y X) ↔ _
  rw [S.b.mem_span_image]
  exact ⟨fun hx a ha => hx (Finsupp.mem_support_iff.mpr ha),
    fun hx a ha => hx a (Finsupp.mem_support_iff.mp ha)⟩

theorem negative_mem {x : L} {r : ℝ} (hr : r < 0) (hx : ⁅j X,x⁆ = (r : ℂ) • x) :
    x ∈ S.negativeAlgebra C ∧ S.proj x = 0 := by
  have hm := mem_eigenSpan_of_ad S.b (fun a => S.weight a X) (j X) (S.eigen X) (r : ℂ) hx
  clear hx
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,rfl⟩ := hz
    change S.weight a X = (r : ℂ) at ha
    obtain ⟨h1,h2⟩ := S.selected_of_negative C a (by rwa [ha,Complex.ofReal_re])
    exact ⟨Submodule.subset_span (Set.mem_image_of_mem S.b h1),S.proj_ne_zero_weight a h2⟩
  | zero => simp
  | add x z _ _ h k => exact ⟨(S.negativeAlgebra C).add_mem h.1 k.1,by simp [h.2,k.2]⟩
  | smul c x _ h => exact ⟨(S.negativeAlgebra C).smul_mem c h.1,by simp [h.2]⟩

theorem cartan_mem (t : H) : j t ∈ S.negativeAlgebra C := by
  have ht : (t : Q) ∈ LieModule.weightSpace Q (0 : H → ℂ) := by
    change (t : Q) ∈ (LieModule.weightSpace Q (0 : H → ℂ) : Submodule ℂ Q)
    rw [S.split.weightSpace_zero]
    exact t.property
  rw [← B.b.linearCombination_repr (t : Q),Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  refine (S.negativeAlgebra C).toSubmodule.sum_mem fun a ha => ?_
  have hw : B.w a = 0 := LinearMap.coe_injective
    (weight_eq_of_basis_repr_ne_zero B.b (fun a => ⇑(B.w a)) B.mem ht
      (Finsupp.mem_support_iff.mp ha))
  rw [map_smul,← S.left]
  have hl : Sum.inl a ∈ S.selected Y X := show (B.w a Y).re ≤ 0 by simp [hw]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem S.b hl))

theorem opposite_mem {z : Q} (hz : z ∈ positiveRootSubmodule H (-Y)) :
    j z ∈ S.negativeAlgebra C := by
  rw [positiveRootSubmodule_eq_span B.b (fun a => ⇑(B.w a)) B.mem] at hz
  induction hz using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,ha,rfl⟩ := hu
    change 0 < (B.w a (-Y)).re at ha
    rw [map_neg,Complex.neg_re,neg_pos] at ha
    rw [← S.left]
    have hl : Sum.inl a ∈ S.selected Y X := ha.le
    exact Submodule.subset_span (Set.mem_image_of_mem S.b hl)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (S.negativeAlgebra C).add_mem hx hy
  | smul t x _ hx => rw [map_smul]; exact (S.negativeAlgebra C).smul_mem t hx

/-- Setting all strictly negative right coordinates to zero recovers the
smaller opposite Borel, with its Cartan component given by `proj`. -/
theorem split_of_zero {x : L} (hx : x ∈ S.negativeAlgebra C)
    (hz : ∀ i, (S.w i X).re < 0 → S.b.coord (.inr i) x = 0) :
    ∃ y ∈ positiveRootSubmodule H (-Y), x = j (S.proj x) + j y := by
  have hm : x ∈ Submodule.span ℂ (S.b '' (Sum.inl '' {a | (B.w a Y).re ≤ 0})) := by
    refine S.b.mem_span_image.mpr ?_
    intro a ha
    have hne : S.b.coord a x ≠ 0 := Finsupp.mem_support_iff.mp ha
    have hs := (S.mem_negativeAlgebra C x).mp hx a hne
    cases a with
    | inl i => exact ⟨i,hs,rfl⟩
    | inr i => exact (hne (hz i hs)).elim
  clear hx hz
  induction hm using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨_,⟨a,ha,rfl⟩,rfl⟩ := hv
    change (B.w a Y).re ≤ 0 at ha
    rcases ha.eq_or_lt with ha | ha
    · refine ⟨0,Submodule.zero_mem _,?_⟩
      rw [S.proj_zero_weight a (C.zero a ha),map_zero,add_zero,S.left]
    · have hw : B.w a ≠ 0 := fun h => by simp [h] at ha
      refine ⟨B.b a,?_,?_⟩
      · rw [positiveRootSubmodule_eq_span B.b (fun a => ⇑(B.w a)) B.mem]
        refine Submodule.subset_span ⟨a,?_,rfl⟩
        change 0 < (B.w a (-Y)).re
        rwa [map_neg,Complex.neg_re,neg_pos]
      · rw [S.proj_ne_zero_weight (.inl a) hw,show ((0 : H) : Q) = 0 from rfl,map_zero,zero_add,S.left]
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add x z _ _ h k =>
    obtain ⟨y,hy,hx⟩ := h
    obtain ⟨w,hw,hz⟩ := k
    refine ⟨y+w,Submodule.add_mem _ hy hw,?_⟩
    rw [map_add,show ((S.proj x + S.proj z : H) : Q) = (S.proj x : Q) + S.proj z from rfl,map_add,map_add,add_add_add_comm,← hx,← hz]
  | smul c x _ h =>
    obtain ⟨y,hy,hx⟩ := h
    refine ⟨c • y,Submodule.smul_mem _ c hy,?_⟩
    rw [map_smul,show ((c • S.proj x : H) : Q) = c • (S.proj x : Q) from rfl,map_smul,map_smul,← smul_add,← hx]

end SymmetricWeightBasis
end Langlands.RealReductive.VoganLieResolution
