import Langlands.Endoscopy.CoTempered.MixedRealization
import Langlands.Endoscopy.CoTempered.MixedInductionProof
import Langlands.Endoscopy.Classification.SummandTrace

/-! # Tempered row bounds without a presentation for the inner induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedRealization
open Langlands.Endoscopy.Classification Packet SmoothRep HarmonicAnalysis
open scoped Classical
universe u v w i g r o a z

/-- A sum of any subset of the rows in a finite family is bounded by the
multiset of the whole family. -/
theorem subfamily_le {I : Type o} {Y : Type*} [Fintype I] {J : I → Type o} [∀ j, Fintype (J j)]
    (f : (Σ j, J j) → Y) (s : Finset I) :
    ∑ j ∈ s, summands (fun b => f ⟨j,b⟩) ≤ summands f := by
  have expand {A : Type o} [Fintype A] (g : A → Y) : summands g = ∑ a, {g a} := by
    rw [Finset.sum_eq_multiset_sum]
    exact (Multiset.sum_map_singleton (summands g) |>.symm).trans (by
      rw [summands, Multiset.map_map]; rfl)
  rw [expand f, Fintype.sum_sigma]
  simp_rw [expand]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
  {R : D.Operators} {y : Key K} (q : B.Presentation y) (N : q.Counts)

/-- For an admissible class, forgetting admissibility adds exactly one
proof coordinate to the index of the summands. -/
def admissibleIndex (x : LocalGroup.Irr.{g,r} (B.group q.residual)) :
    N.Summand x ≃ (MixedAubert.counts q N).Summand x.val where
  toFun b := ⟨⟨x.property⟩,b⟩
  invFun b := b.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Independence on the ambient group identifies the full multiset, including
repetitions, from the character of the induction. -/
theorem summands_of_character (S : R.Splitting q N) (hi : B.Independent y) (c : q.Class)
    {J : Type*} [Fintype J] (f : J → LocalGroup.Irr.{g,r} (B.group y))
    (he : ∀ t, Character.distribution (B.group y).haar (R.ind q c) (R.adm q c) t =
      ∑ j, (B.group y).theta (f j) t) :
    summands ((MixedAubert.counts q N).label c.val.val) = summands (fun j => (f j).val) := by
  let a := N.label c.val ∘ (admissibleIndex q N c.val).symm
  have hc : (∑ b, Finsupp.single (a b) (1 : ℂ)) = ∑ j, Finsupp.single (f j) (1 : ℂ) := by
    apply B.S.realize_injective hi
    funext t
    rw [← (admissibleIndex q N c.val).sum_comp]
    simp only [a, Function.comp_apply, Equiv.symm_apply_apply, map_sum, Finset.sum_apply,
      B.S.realize_single (G := (B.P y).group), one_mul]
    have hs := (S c).trace_scalar (B.group y) (R.adm q c) (fun b => (N.label c.val b).property)
      LinearMap.id (fun _ => 1) (fun _ _ => (one_smul ℂ _).symm) t
    simp only [one_mul] at hs
    exact hs.symm.trans (he t)
  have hm : summands a = summands f := by
    apply Multiset.ext.mpr
    intro x
    apply Nat.cast_injective (R := ℂ)
    simpa only [Finsupp.finsetSum_apply, Finsupp.single_apply, summands, Multiset.count_map,
      ← Finset.filter_val, ← Finset.card_def, eq_comm (a := x), Finset.sum_boole] using
      DFunLike.congr_fun hc x
  have hv := congrArg (Multiset.map Subtype.val) hm
  simp only [summands, Multiset.map_map] at hv
  exact hv

variable {q} {Z : Type z} {M : MixedBlocks Z}
    {p₀ : IrreducibleIsoClass.{0,g,r} ℂ (B.group q.residual).X → Option (TemperedBlockMultiset Z)}
    {p : IrreducibleIsoClass.{0,g,r} ℂ (B.group y).X → Option (TemperedBlockMultiset Z)}

/-- One common packet bounds any one or two distinct inducing classes with
parameter `φ`, even if no inner induction is available. -/
theorem TemperedInduction.rows (A : TemperedInduction R q M p₀ p)
    (S : R.Splitting q N) (hi : B.Independent y) (φ : TemperedBlockMultiset Z) :
    ∃ m : Multiset (IrreducibleIsoClass.{0,g,r} ℂ (B.group y).X),
      m.Nodup ∧ (∀ x ∈ m, p x = some (M.extend φ)) ∧
      (∀ c : q.Class, p₀ c.val.val = some φ →
        summands ((MixedAubert.counts q N).label c.val.val) ≤ m) ∧
      ∀ c c' : q.Class, p₀ c.val.val = some φ → p₀ c'.val.val = some φ →
        c.val.val ≠ c'.val.val → summands ((MixedAubert.counts q N).label c.val.val) +
          summands ((MixedAubert.counts q N).label c'.val.val) ≤ m := by
  by_cases h : ∃ c : q.Class, p₀ c.val.val = some φ
  · obtain ⟨u, e, H, hr, ha, _, free, param, compare⟩ := A φ h
    let toY := MixedHead.identify (B := B) y u ha
    let f := fun a : H.Occ => (toY ((B.packet u).label (H.matchOcc a))).val
    have inj : Function.Injective f := by
      intro a b hab
      exact H.matchOcc.injective (free (toY.injective (Subtype.ext hab)))
    have row (c : q.Class) (hc : p₀ c.val.val = some φ) :
        ∃ j, MixedHead.identify q.residual e.residual hr ((B.packet e.residual).label j) = c.val ∧
          summands ((MixedAubert.counts q N).label c.val.val) = summands (fun b => f ⟨j,b⟩) := by
      obtain ⟨j, hj, he⟩ := compare c hc
      refine ⟨j, hj, ?_⟩
      rw [summands_of_character q N S hi c (fun b => toY (H.label ((B.packet e.residual).label j) b)) he]
      simp only [f, H.preserves]
    refine ⟨summands f, Multiset.Nodup.map inj Finset.univ.nodup, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
      exact param _
    · intro c hc
      obtain ⟨j, _, eq⟩ := row c hc
      rw [eq]
      simpa only [Finset.sum_singleton] using subfamily_le f {j}
    · intro c c' hc hc' hn
      obtain ⟨j, hj, ej⟩ := row c hc
      obtain ⟨k, hk, ek⟩ := row c' hc'
      have hne : j ≠ k := by
        rintro rfl
        exact hn (congrArg Subtype.val (hj.symm.trans hk))
      rw [ej, ek]
      simpa only [Finset.sum_pair hne] using subfamily_le f {j,k}
  · exact ⟨0, by simp, by simp, fun c hc => (h ⟨c,hc⟩).elim, fun c _ hc => (h ⟨c,hc⟩).elim⟩

/-- The tempered part of the mixed induction data depends only on the outer
induction and its character comparisons. -/
theorem TemperedInduction.bounds (A : TemperedInduction R q M p₀ p)
    (S : R.Splitting q N) (hi : B.Independent y) :
    let P := MixedAubert.classes (G := B.group q.residual) (B.packet q.residual)
    Nonempty (TemperedBounds M (fun x φ => x ∈ P.Support ∧ p₀ x = some φ)
      (MixedAubert.counts q N).label) ∧
    ∀ x ∈ P.Support, ∀ φ, p₀ x = some φ →
      ∀ b, p ((MixedAubert.counts q N).label x b) = some (M.extend φ) := by
  intro P
  choose m hm using A.rows N S hi
  have one (x) (hx : x ∈ P.Support) (φ) (hp : p₀ x = some φ) :
      summands ((MixedAubert.counts q N).label x) ≤ m φ := by
    obtain ⟨j, rfl⟩ := hx
    exact (hm φ).2.2.1 ((B.packet q.residual).toSupport j) hp
  constructor
  · refine ⟨⟨Function.extend M.extend m (fun _ => 0), ?_, ?_, ?_⟩⟩
    · intro x φ _
      rw [M.extend_injective.extend_apply]
      exact (hm φ).1
    · rintro x φ ⟨hx, hp⟩
      rw [M.extend_injective.extend_apply]
      exact one x hx φ hp
    · rintro _ _ φ ⟨⟨j, rfl⟩, hj⟩ ⟨⟨k, rfl⟩, hk⟩ hne
      rw [M.extend_injective.extend_apply]
      exact (hm φ).2.2.2 ((B.packet q.residual).toSupport j) ((B.packet q.residual).toSupport k)
        hj hk hne
  · intro x hx φ hp b
    apply (hm φ).2.1
    exact Multiset.subset_of_le (one x hx φ hp) (Multiset.mem_map.mpr ⟨b, by simp, rfl⟩)

end Langlands.Endoscopy.CoTempered.MixedRealization
