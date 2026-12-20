import Langlands.Endoscopy.CoTempered.MixedAubert
import Langlands.Endoscopy.CoTempered.MixedInductionProof
import Langlands.Endoscopy.ECR.FormalCharacters

/-! # Transport of mixed induction across the signed Aubert comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet Langlands.Endoscopy.Classification
open scoped Classical

universe u v w i g r o z c s t j l
namespace MixedAubert

/-- There is no cancellation when the sign is constant on each fibre of the label map. -/
private theorem norm_coefficient {I Y : Type*} [Fintype I] [DecidableEq Y]
    (f : I → Y) (ε : I → ℂ)
    (hs : ∀ i, ε i ^ 2 = 1) (hf : ∀ i j, f i = f j → ε i = ε j) (y : Y) :
    ‖(∑ i, Finsupp.single (f i) (ε i)) y‖ = ((summands f).count y : ℝ) := by
  let F := Finset.univ.filter fun i => y = f i
  have hc : (summands f).count y = F.card := by
    rw [summands, Multiset.count_map, Finset.card_def]
    rfl
  have he : (∑ i, Finsupp.single (f i) (ε i)) y = ∑ i ∈ F, ε i := by
    dsimp only [F]
    rw [Finsupp.finsetSum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finsupp.single_apply, eq_comm (a := f i)]
  rw [he, hc]
  rcases F.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [h]
  have hconst : ∑ j ∈ F, ε j = ∑ _ ∈ F, ε i := by
    refine Finset.sum_congr rfl fun j hj => hf j i ?_
    exact (Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hi).2
  rw [hconst, Finset.sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast,
    Complex.norm_eq_one_of_pow_eq_one (hs i) (by decide), mul_one]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}
  {p : B.Presentation x} {N : p.Counts} {q : B.Presentation y} {H : q.Counts}

/-- Restrict the induction conditions on all irreducibles to admissible classes. -/
private theorem restrict_counts (q : B.Presentation y) (H : q.Counts)
    (h : (counts q H).MultiplicityFree ∧ (counts q H).Disjoint) :
    H.MultiplicityFree ∧ H.Disjoint := by
  have support (a) (ha : a ∈ (B.packet q.residual).Support) :
      a.val ∈ (classes (G := B.group q.residual) (B.packet q.residual)).Support := by
    obtain ⟨k, hk⟩ := ha
    exact ⟨k, congrArg Subtype.val hk⟩
  constructor
  · intro a ha b d he
    have hl := h.1 a.val (support a ha) (a₁ := ⟨⟨a.property⟩, b⟩)
      (a₂ := ⟨⟨a.property⟩, d⟩) (congrArg Subtype.val he)
    exact eq_of_heq (Sigma.mk.inj hl).2
  · intro a ha b hb hab j k he
    exact h.2 a.val (support a ha) b.val (support b hb) (fun e => hab (Subtype.ext e))
      ⟨⟨a.property⟩, j⟩ ⟨⟨b.property⟩, k⟩ (congrArg Subtype.val he)

/-- Character independence recovers unsigned multiplicities even before using
multiplicity one on either side. -/
theorem Comparison.summands_eq (J : Comparison p N q H) (hi : B.Independent y) (a : p.Class) :
    summands (fun b => J.ambient (N.label a.val b)) = summands (H.label (J.residual a.val)) := by
  have he : (∑ b, Finsupp.single (J.ambient (N.label a.val b)) (J.sign (N.label a.val b))) =
      ∑ d, Finsupp.single (H.label (J.residual a.val) d) (J.scalar a) := by
    apply B.S.realize_injective hi
    funext f
    simp only [map_sum, Finset.sum_apply, B.S.realize_single (G := (B.P y).group),
      ← Finset.mul_sum]
    exact J.commute a f
  apply Multiset.ext.mpr
  intro z
  apply Nat.cast_injective (R := ℝ)
  have hl := norm_coefficient (fun b => J.ambient (N.label a.val b))
    (fun b => J.sign (N.label a.val b)) (fun _ => J.sign_sq _)
    (fun _ _ h => congrArg J.sign (J.ambient.injective h)) z
  have hr := norm_coefficient (H.label (J.residual a.val)) (fun _ => J.scalar a)
    (fun _ => J.scalar_sq a) (fun _ _ _ => rfl) z
  exact hl.symm.trans ((congrArg (fun v => ‖v z‖) he).trans hr)

end MixedAubert

/-- The mixed case of the induction hypotheses in AGIKMS Lemma 1.10.2, on both sides
of the Aubert comparison used just before Lemma 7.6.1. -/
theorem mixedAubert : MixedAubertStatement.{u,v,w,i,g,r,o,z,c,s,t,j,l} := by
  intro W _ _ K B x y p N q H Z A inputs J hi
  obtain ⟨hfree, hsep⟩ := MixedAubert.restrict_counts q H
    (mixedInduction A (MixedAubert.counts q H) inputs).2.2
  have eq := J.summands_eq hi
  refine ⟨hfree, hsep, ?_, ?_, eq⟩
  · intro a ha b d he
    have hn : (summands fun k => J.ambient (N.label a k)).Nodup := by
      rw [eq ⟨a, ha⟩]
      exact Multiset.Nodup.map (hfree _ (J.support a ha)) Finset.univ.nodup
    exact Multiset.inj_on_of_nodup_map hn b (by simp) d (by simp) (congrArg J.ambient he)
  · have occurs (a) (ha : a ∈ (B.packet p.residual).Support) (b : N.Summand a) :
        ∃ d, H.label (J.residual a) d = J.ambient (N.label a b) := by
      have hm : J.ambient (N.label a b) ∈ summands (H.label (J.residual a)) := by
        rw [← eq ⟨a, ha⟩]
        exact Multiset.mem_map.mpr ⟨b, by simp, rfl⟩
      obtain ⟨d, _, hd⟩ := Multiset.mem_map.mp hm
      exact ⟨d, hd⟩
    intro a ha b hb hab j k he
    obtain ⟨d, hd⟩ := occurs a ha j
    obtain ⟨e, he'⟩ := occurs b hb k
    exact hsep _ (J.support a ha) _ (J.support b hb) (J.residual.injective.ne hab) d e
      (hd.trans ((congrArg J.ambient he).trans he'.symm))

end Langlands.Endoscopy.CoTempered
