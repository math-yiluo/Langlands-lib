import Langlands.Representation.CuspidalInduction.OrbitAverage
import Langlands.Representation.Jacquet.Coinvariants
/-! Detect a nonzero Jacquet class using increasing compact subgroups.
Only injectivity at the forward crossings is needed for this direction. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact.CharZero
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V}

namespace OrbitGroup

/-- Vanishing after averaging transfers to the smaller subgroup if the
test vanishes outside it. Summing over distinct orbit vectors avoids the
need for an index normalization or a quotient Haar measure. -/
theorem shrink (P U : OrbitGroup π) (sub : P.H ≤ U.H) (T : Module.End κ V) (v : V)
    (kill : T (U.avg v) = 0)
    (off : ∀ u ∈ U.H, u ∉ P.H → T (π u v) = 0) : T (P.avg v) = 0 := by
  classical
  let A := orbit (π.comp P.H.subtype) v
  let B := orbit (π.comp U.H.subtype) v
  have inc : A ⊆ B := by
    rintro _ ⟨u,rfl⟩
    exact ⟨⟨u.val,sub u.property⟩,rfl⟩
  let _ : Finite A := P.finite v
  let _ : Finite B := U.finite v
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have eq : (∑ x : A, T x.val) = ∑ y : B, T y.val := by
    refine Fintype.sum_of_injective (Set.inclusion inc) (Set.inclusion_injective inc) _ _ ?_
      (fun _ => rfl)
    rintro ⟨y,⟨g,rfl⟩⟩ h
    exact off _ g.property (fun hg => h ⟨⟨_,⟨⟨g.val,hg⟩,rfl⟩⟩,rfl⟩)
  change T (orbitMean (π.comp U.H.subtype) v) = 0 at kill
  change T (orbitMean (π.comp P.H.subtype) v) = 0
  rw [orbitMean_eq_finiteMean] at kill ⊢
  unfold finiteMean at kill ⊢
  rw [map_smul,map_sum,smul_eq_zero] at kill
  have hn : (Fintype.card B : κ)⁻¹ ≠ 0 := inv_ne_zero
    (by rw [← Nat.card_eq_fintype_card]; exact (U.unit v).ne_zero)
  rw [map_smul,map_sum,eq,kill.resolve_left hn,smul_zero]

theorem eventually_zero (P : ℕ → OrbitGroup π) {U : Subgroup G}
    (grow : Monotone fun i => (P i).H) (exhaust : ∀ g ∈ U, ∃ i, g ∈ (P i).H)
    {w : V} (hw : Jacquet.mk π U w = 0) :
    ∃ i, ∀ j ≥ i, (P j).avg w = 0 := by
  rw [Jacquet.mk_eq_zero,Jacquet.relations_eq_span] at hw
  induction hw using Submodule.span_induction with
  | mem x h =>
    obtain ⟨⟨u,v⟩,rfl⟩ := h
    obtain ⟨i,hi⟩ := exhaust _ u.property
    refine ⟨i,fun j hj => ?_⟩
    change (P j).avg (π u.val v - v) = 0
    rw [map_sub,(P j).right (grow hj hi),sub_self]
  | zero => exact ⟨0,fun j _ => map_zero _⟩
  | add _ _ _ _ h k =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := k
    refine ⟨max i j,fun n hn => ?_⟩
    rw [map_add,hi n ((le_max_left _ _).trans hn),hj n ((le_max_right _ _).trans hn),zero_add]
  | smul c _ _ h =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,fun j hj => by rw [map_smul,hi j hj,smul_zero]⟩

end OrbitGroup

structure Travel (π : Representation κ G V) (U : Subgroup G) where
  P : ℕ → OrbitGroup π
  Q : ℕ → OrbitGroup π
  W : ℕ → Submodule κ V
  inc : Monotone fun i => (P i).H
  exhaust : ∀ g ∈ U, ∃ i, g ∈ (P i).H
  contained : ∀ i, (P i).H ≤ U
  back : ∀ i, ∀ v ∈ W i ⊓ fixedVectors π (P i).H,
    ∃ a ∈ W i ⊓ fixedVectors π (Q i).H, (P i).avg a = v
  forward : ∀ i, ∀ a ∈ W i ⊓ fixedVectors π (Q i).H, (P (i+1)).avg a ∈ W (i+1)
  injects : ∀ i, ∀ a ∈ W i ⊓ fixedVectors π (Q i).H, (P (i+1)).avg a = 0 → a = 0

namespace Travel
variable {U : Subgroup G} (d : Travel π U)

def source : Submodule κ V := d.W 0 ⊓ fixedVectors π (d.P 0).H

theorem survives (w : V) (hw : w ∈ d.source) (ne : w ≠ 0) (i : ℕ) :
    (d.P i).avg w ∈ d.W i ∧ (d.P i).avg w ≠ 0 := by
  induction i with
  | zero => rw [(d.P 0).id hw.2]; exact ⟨hw.1,ne⟩
  | succ i ih =>
    obtain ⟨a,ha,e⟩ := d.back i _ ⟨ih.1,(d.P i).fixed w⟩
    have step := (d.P i).nested (d.P (i+1)) (d.inc (Nat.le_succ i))
    have eq : (d.P (i+1)).avg a = (d.P (i+1)).avg w := by
      rw [← (step a).2,e,(step w).2]
    rw [← eq]
    refine ⟨d.forward i a ha,fun h => ih.2 ?_⟩
    rw [← e,d.injects i a ha h,map_zero]

theorem jacquet_injective :
    Function.Injective ((Jacquet.mk π U).comp d.source.subtype) := by
  intro x y h
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra he
  have k : Jacquet.mk π U (x.val - y.val) = 0 := by rw [map_sub,sub_eq_zero]; exact h
  obtain ⟨i,hi⟩ := OrbitGroup.eventually_zero d.P d.inc d.exhaust k
  exact (d.survives _ (d.source.sub_mem x.property y.property) he i).2 (hi i le_rfl)

theorem impossible (vanish : Subsingleton (Jacquet.Coinvariants π U)) :
    d.source = ⊥ := by
  apply eq_bot_iff.mpr
  intro w hw
  have h : (⟨w,hw⟩ : d.source) = 0 := d.jacquet_injective (Subsingleton.elim _ _)
  exact (Submodule.mem_bot κ).mpr (congrArg Subtype.val h)

end Travel
end CuspidalInduction
