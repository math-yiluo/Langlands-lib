import Langlands.Representation.CuspidalInduction.GermPath
/-! Finite traversal of an interval. The proof by a supremum does not
assume local finiteness of a parametrized list of wall times. -/
noncomputable section
namespace CuspidalInduction
open Filter Topology
universe v
variable {T : Type v} [TopologicalSpace T] {A : Strata T} {first : T → T → T}

theorem traverse (a y z : T) (p : ℝ → T) {s : ℝ} (hs : 0 ≤ s)
    (ha : p 0 = a) (hy : p s = y) (cont : ContinuousOn p (Set.Icc 0 s))
    (whole : A.WholeFaces)
    (atStart : ∀ t ∈ Set.Ico 0 s, A.face (p t) (first (p t) y))
    (common : ∀ t ∈ Set.Ico 0 s, A.cell (first (p t) y) = A.cell (first (p t) z))
    (out : ∀ t ∈ Set.Ico 0 s, ∀ᶠ u in 𝓝[>] t, p u ∈ A.cell (first (p t) y)) :
    Relation.ReflTransGen (sameGerm A first y z) a y := by
  let path := Relation.ReflTransGen (sameGerm A first y z) a
  let S := {t : ℝ | t ∈ Set.Icc 0 s ∧ path (p t)}
  have init : 0 ∈ S := ⟨⟨le_rfl,hs⟩,by rw [ha]⟩
  have bd : BddAbove S := ⟨s,fun _ ht => ht.1.2⟩
  let r := sSup S
  have hr : r ∈ closure S := csSup_mem_closure ⟨0,init⟩ bd
  have le : r ∈ Set.Icc 0 s := closure_minimal (fun _ ht => ht.1) isClosed_Icc hr
  have step : path (p r) := by
    have h : Tendsto p (𝓝[S] r) (𝓝 (p r)) :=
      (cont r le).mono_left (nhdsWithin_mono r (show S ⊆ Set.Icc 0 s from fun _ ht => ht.1))
    have : (𝓝[S] r).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr
    obtain ⟨t,ht,near⟩ := (eventually_mem_nhdsWithin.and (h.eventually (A.near _))).exists
    rcases (show t ≤ r from le_csSup bd ht).eq_or_lt with e|lt
    · rw [← e];exact ht.2
    have ht' : t ∈ Set.Ico 0 s := ⟨ht.1.1,lt.trans_le le.2⟩
    have hc := whole _ _ (atStart t ht')
    exact Relation.ReflTransGen.tail ht.2
      ⟨common t ht',closure_minimal hc isClosed_closure near⟩
  have endpt : r = s := by
    by_contra hn
    have h : r ∈ Set.Ico 0 s := ⟨le.1,lt_of_le_of_ne le.2 hn⟩
    have hlt : ∀ᶠ u in 𝓝[>] r, u < s := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.2)
    obtain ⟨u,hu,k,l⟩ := (eventually_mem_nhdsWithin.and ((out r h).and hlt)).exists
    have up : r < u := hu
    have mem : u ∈ S :=
      ⟨⟨le.1.trans up.le,l.le⟩,Relation.ReflTransGen.tail step ⟨common r h,subset_closure k⟩⟩
    exact up.not_ge (le_csSup bd mem)
  rw [endpt,hy] at step
  exact step

end CuspidalInduction
