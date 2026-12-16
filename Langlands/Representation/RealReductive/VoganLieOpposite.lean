import Langlands.Representation.RealReductive.VoganLieNegative
import Langlands.Representation.RealReductive.VoganLieTriangular
import Langlands.Representation.RealReductive.VoganLieDescent

/-! # The opposite-root flag of a symmetric weight basis -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution.SymmetricWeightBasis
open Langlands.Algebra.HarishChandra
universe q u i
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ Q} {j : Q →ₗ⁅ℂ⁆ L} {B : WeightBasis H} {J : Type i} {Y X : H}
  (S : SymmetricWeightBasis j B J) (C : GradingChamber B Y X)
local notation "I" => Fin B.n ⊕ J

include C in
private theorem mixed (k : J) (a : Fin B.n) (c : J) (ha : (B.w a Y).re ≤ 0)
    (hc : (S.w c Y).re ≤ (S.w k Y).re) :
    S.b.coord (.inr k) ⁅S.b (.inl a),S.b (.inr c)⁆ =
      S.w k (S.proj (S.b (.inl a))) * S.b.coord (.inr k) (S.b (.inr c)) := by
  rcases ha.eq_or_lt with ha | ha
  · rw [S.proj_zero_weight a (C.zero a ha),S.left]
    exact S.eigen_coord ⟨B.b a,S.zero_mem a (C.zero a ha)⟩ (.inr k) _
  · have hw : B.w a ≠ 0 := fun he => by simp [he] at ha
    rw [S.proj_ne_zero_weight (.inl a) hw,map_zero,zero_mul]
    by_contra hn
    have he : (S.w k Y).re = (B.w a Y).re + (S.w c Y).re :=
      (congrArg Complex.re (S.bracket_weight _ _ _ hn Y)).trans (Complex.add_re _ _)
    linarith

private def cut (Y : H) (k : J) : Set I :=
  {a | Sum.elim (fun i => (B.w i Y).re ≤ 0) (fun i => (S.w i Y).re ≤ (S.w k Y).re) a}

include C in
private theorem coord_on_cut (k : J) {x z : L} (hx : x ∈ Submodule.span ℂ (S.b '' S.cut Y k))
    (hz : z ∈ Submodule.span ℂ (S.b '' S.cut Y k)) :
    S.b.coord (.inr k) ⁅x,z⁆ = S.w k (S.proj x) * S.b.coord (.inr k) z -
      S.w k (S.proj z) * S.b.coord (.inr k) x := by
  induction hx, hz using Submodule.span_induction₂ with
  | mem_mem x z hx hz =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨c,hc,rfl⟩ := hz
    cases a with
    | inl a =>
      cases c with
      | inl c =>
        rw [S.left,S.left,← LieHom.map_lie,S.coord_right_image,S.coord_right_image,
          S.coord_right_image,mul_zero,mul_zero,sub_zero]
      | inr c => rw [S.mixed C k a c ha hc,S.proj_right,map_zero,zero_mul,sub_zero]
    | inr a =>
      cases c with
      | inl c =>
        rw [← lie_skew,map_neg,S.mixed C k c a hc ha,S.proj_right,map_zero,zero_mul,zero_sub]
      | inr c =>
        obtain ⟨v,hv⟩ := S.bracket a c
        rw [hv,S.coord_right_image,S.proj_right,S.proj_right,map_zero,zero_mul,zero_mul,sub_zero]
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ hx hz => rw [add_lie,map_add,hx,hz,map_add,map_add,map_add]; ring
  | add_right _ _ _ _ _ _ hx hz => rw [lie_add,map_add,hx,hz,map_add,map_add,map_add]; ring
  | smul_left _ _ _ _ _ hx =>
    simp only [smul_lie,map_smul,hx,smul_eq_mul]
    ring
  | smul_right _ _ _ _ _ hx =>
    simp only [lie_smul,map_smul,hx,smul_eq_mul]
    ring

private theorem mem_cut (k : J) {x : L} (hx : x ∈ S.negativeAlgebra C)
    (hd : ∀ i, (S.w i X).re < 0 → (S.w k Y).re < (S.w i Y).re → S.b.coord (.inr i) x = 0) :
    x ∈ Submodule.span ℂ (S.b '' S.cut Y k) := by
  refine S.b.mem_span_image.mpr ?_
  intro a ha
  have hne : S.b.coord a x ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hs := (S.mem_negativeAlgebra C x).mp hx a hne
  cases a with
  | inl a => exact hs
  | inr i => exact le_of_not_gt fun h => hne (hd i hs h)

variable [Fintype J]

/-- The strictly negative complementary directions for `X`, listed for removal
by weakly decreasing real weight at `Y`. -/
def removalOrder (Y X : H) : List J :=
  (Finset.univ.filter fun i => (S.w i X).re < 0).toList.mergeSort
    (fun a c => decide ((S.w c Y).re ≤ (S.w a Y).re))

theorem mem_removalOrder (Y X : H) (k : J) : k ∈ S.removalOrder Y X ↔ (S.w k X).re < 0 := by
  simp [removalOrder]

theorem nodup_removalOrder (Y X : H) : (S.removalOrder Y X).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem triangular : TriangularCoordinates (S.negativeAlgebra C) (S.removalOrder Y X)
    (fun a => (S.w a Y).re) (fun a => S.b (.inr a)) (fun a => S.b.coord (.inr a))
    (fun a => S.proj.dualMap (S.w a)) := by
  refine ⟨S.nodup_removalOrder Y X,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold removalOrder
    simpa using List.pairwise_mergeSort (le := fun a c => decide ((S.w c Y).re ≤ (S.w a Y).re))
      (fun a b c => by simp only [decide_eq_true_eq]; exact fun h h' => h'.trans h)
      (fun a c => by simpa using le_total (S.w c Y).re (S.w a Y).re)
      (Finset.univ.filter fun i => (S.w i X).re < 0).toList
  · intro a ha
    have hm : Sum.inr a ∈ S.selected Y X := (S.mem_removalOrder Y X a).mp ha
    exact Submodule.subset_span (Set.mem_image_of_mem S.b hm)
  · intro i _
    simp [Module.Basis.coord_apply,Module.Basis.repr_self]
  · intro i _ k _ hki
    simp [Module.Basis.coord_apply,Module.Basis.repr_self,hki]
  · intro i _
    change S.w i (S.proj (S.b (.inr i))) = 0
    rw [S.proj_right,map_zero]
  · intro i _ x hx z hz
    change S.w i (S.proj ⁅x,z⁆) = 0
    rw [(S.bracket_span C hx hz).2,map_zero]
  · intro k _ x hx z hz hd
    apply S.coord_on_cut C k
    · exact S.mem_cut C k hx fun i hi ht => (hd i ((S.mem_removalOrder Y X i).mpr hi) ht).1
    · exact S.mem_cut C k hz fun i hi ht => (hd i ((S.mem_removalOrder Y X i).mpr hi) ht).2

include C in
/-- Adjoin every strictly negative complementary direction, retaining its
weight once per basis vector. -/
theorem oppositeFlag : Nonempty (OppositeFlag j Y X ((S.removalOrder Y X).reverse.map S.w)) := by
  obtain ⟨A,hA,hf⟩ := (S.triangular C).flag
  refine ⟨⟨A,S.negativeAlgebra C,S.proj,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun t => ⟨(hA _).mpr ⟨S.cartan_mem C t,fun k _ => S.coord_right_image k t⟩,
      S.proj_cartan t⟩
  · exact fun y hy => ⟨(hA _).mpr ⟨S.opposite_mem C hy,fun k _ => S.coord_right_image k y⟩,
      S.proj_opposite hy⟩
  · intro a ha
    obtain ⟨hm,hz⟩ := (hA a).mp ha
    exact S.split_of_zero C hm fun i hi => hz i ((S.mem_removalOrder Y X i).mpr hi)
  · exact fun _ hx _ hz => (S.bracket_span C hx hz).2
  · exact fun _ _ hr he => S.negative_mem C hr he
  · rw [List.map_map]
    exact hf

end Langlands.RealReductive.VoganLieResolution.SymmetricWeightBasis
