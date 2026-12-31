import Langlands.Representation.CuspidalInduction.AverageSupport
import Langlands.Representation.Jacquet.Coinvariants

/-! A contracting filter kills the averaged orbit by Jacquet vanishing.
The relation span only involves finite sums, so pointwise eventual
contraction suffices. No uniform contraction of an infinite radical
and no countability of the filter are needed. -/
noncomputable section
namespace CuspidalInduction.Cover
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}

variable [IsTopologicalGroup E] {V I : Type*} [AddCommGroup V] [Module κ V]
    {π : Representation κ E V} {l : Filter I} {g : I → E}

theorem average_zero (B : CompactOpenData κ E) (sm : IsSmooth π) (N : Subgroup E)
    (van : Subsingleton (Jacquet.Coinvariants π N))
    (small : ∀ n ∈ N, ∀ᶠ i in l, g i * n * (g i)⁻¹ ∈ B.H)
    (v : V) : ∀ᶠ i in l, B.avg sm (π (g i) v) = 0 := by
  let Z : Submodule κ V := {
    carrier := {w | ∀ᶠ i in l, B.avg sm (π (g i) w) = 0}
    zero_mem' := Eventually.of_forall fun _ => by simp
    add_mem' := fun ha hb => (Eventually.and ha hb).mono fun _ h => by
      rw [map_add,map_add,h.1,h.2,add_zero]
    smul_mem' := fun c _ ha => Eventually.mono ha fun _ h => by
      rw [map_smul,map_smul,h,smul_zero] }
  have sub : Jacquet.relations π N ≤ Z := by
    rw [Jacquet.relations_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,w⟩,rfl⟩
    change ∀ᶠ i in l, B.avg sm (π (g i) (π n.val w - w)) = 0
    filter_upwards [small n.val n.property] with i hi
    have eq := B.right sm hi (π (g i) w)
    have ins : π (g i * n.val * (g i)⁻¹) (π (g i) w) = π (g i) (π n.val w) := by
      rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,Module.End.mul_apply]
    rw [ins] at eq
    rw [map_sub,map_sub,eq,sub_self]
  exact sub ((Jacquet.mk_eq_zero π N v).mp (van.elim _ _))

theorem average_zero_compact (B : CompactOpenData κ E) (sm : IsSmooth π) (N : Subgroup E)
    (van : Subsingleton (Jacquet.Coinvariants π N))
    (small : ∀ n ∈ N, ∀ᶠ i in l, g i * n * (g i)⁻¹ ∈ B.H)
    {d : I → E} {C : Set E} (cp : IsCompact C) (dc : ∀ᶠ i in l, d i ∈ C) (v : V) :
    ∀ᶠ i in l, B.avg sm (π (g i * d i) v) = 0 := by
  let S := (fun e => π e v) '' C
  have fs : S.Finite := finite_compact_orbit sm v cp
  have ev : ∀ᶠ i in l, ∀ w ∈ S, B.avg sm (π (g i) w) = 0 :=
    fs.eventually_all.mpr fun w _ => average_zero B sm N van small w
  filter_upwards [dc,ev] with i hi hw
  rw [map_mul,Module.End.mul_apply]
  exact hw _ ⟨_,hi,rfl⟩

end CuspidalInduction.Cover
