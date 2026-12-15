import Langlands.GroupTheory.RestrictedProductLocalCharts
import Langlands.Covering.KazhdanPatterson.KPOutsideLevelCompressionStatement

/-! # Open product coordinates for finite tests and a compact outside level -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter
open scoped Classical RestrictedProduct

variable {I P : Type} {G : I → Type} [∀ i, Group (G i)] (U : ∀ i, Subgroup (G i))
  (v : P ↪ I) (S : Set I)

/-- Outside the selected places and a second block, only level coordinates occur. -/
abbrev KPBlockTail := ∀ i : ↥((Set.range v ∪ S)ᶜ : Set I), U i.val

/-- Coordinates for selected places, the second block, and the remaining levels. -/
abbrev KPBlockDomain := (∀ p, G (v p)) × (∀ i : S, G i.val) × KPBlockTail U v S

local notation "D" => KPBlockDomain U v S
local notation "R" => (Πʳ i, [G i, U i])

private def assemble (z : D) (i : I) : G i :=
  if h : i ∈ Set.range v then h.choose_spec ▸ z.1 h.choose
  else if e : i ∈ S then z.2.1 ⟨i,e⟩
  else (z.2.2 ⟨i, fun h' => h'.elim h e⟩).val

private theorem at_selected (z : D) (p : P) : assemble U v S z (v p) = z.1 p := by
  have h : v p ∈ Set.range v := ⟨p,rfl⟩
  rw [assemble, dite_eq_left h]
  have heq : ∀ (q : P) (hq : v q = v p), (hq ▸ z.1 q : G (v p)) = z.1 p := by
    intro q hq
    obtain rfl := v.injective hq
    rfl
  exact heq _ _

private theorem at_second (z : D) (i : S) (hi : i.val ∉ Set.range v) :
    assemble U v S z i.val = z.2.1 i := by
  rw [assemble, dite_eq_right hi, dite_eq_left i.property]

private theorem at_tail (z : D) (i : ↥((Set.range v ∪ S)ᶜ : Set I)) :
    assemble U v S z i.val = (z.2.2 i).val := by
  rw [assemble, dite_eq_right (fun h => i.property (Or.inl h)), dite_eq_right (fun h => i.property (Or.inr h))]

variable [Finite P] [Finite S]

private theorem block_cofinite : cofinite ≤ 𝓟 ((Set.range v ∪ S)ᶜ) :=
  le_principal_iff.mpr ((Set.finite_range v).union (Set.toFinite S)).compl_mem_cofinite

/-- Insert the three blocks in the restricted product. -/
def kpBlockMap : D →* R where
  toFun z := ⟨assemble U v S z, by
    filter_upwards [le_principal_iff.mp (block_cofinite v S)] with i hi
    rw [at_tail U v S z ⟨i,hi⟩]
    exact (z.2.2 ⟨i,hi⟩).property⟩
  map_one' := by
    apply RestrictedProduct.ext
    intro i
    change assemble U v S 1 i = 1
    by_cases h : i ∈ Set.range v
    · obtain ⟨p,rfl⟩ := h
      rw [at_selected]; rfl
    by_cases e : i ∈ S
    · exact at_second U v S 1 ⟨i,e⟩ h
    exact at_tail U v S 1 ⟨i,fun h' => h'.elim h e⟩
  map_mul' z w := by
    apply RestrictedProduct.ext
    intro i
    change assemble U v S (z * w) i = assemble U v S z i * assemble U v S w i
    by_cases h : i ∈ Set.range v
    · obtain ⟨p,rfl⟩ := h
      simp only [at_selected]; rfl
    by_cases e : i ∈ S
    · simp only [at_second U v S _ ⟨i,e⟩ h]; rfl
    simp only [at_tail U v S _ ⟨i,fun h' => h'.elim h e⟩]; rfl

namespace kpBlockMap

variable {v S} (hd : ∀ p, v p ∉ S)

theorem selected (z : D) (p : P) : kpBlockMap U v S z (v p) = z.1 p := at_selected U v S z p

include hd in
theorem second (z : D) (i : S) : kpBlockMap U v S z i.val = z.2.1 i :=
  at_second U v S z i (by rintro ⟨p,hp⟩; exact hd p (hp.symm ▸ i.property))

theorem tail (z : D) (i : ↥((Set.range v ∪ S)ᶜ : Set I)) : kpBlockMap U v S z i.val = (z.2.2 i).val :=
  at_tail U v S z i

include hd in
theorem injective : Function.Injective (kpBlockMap U v S) := by
  intro z w hw
  refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => Subtype.ext ?_))
  · rw [← selected U z p, ← selected U w p, hw]
  · rw [← second U hd z i, ← second U hd w i, hw]
  · rw [← tail U z i, ← tail U w i, hw]

variable [∀ i, TopologicalSpace (G i)]

include hd in
theorem continuous : Continuous (kpBlockMap U v S) := by
  let f (z : D) : Πʳ i, [G i, U i]_[𝓟 ((Set.range v ∪ S)ᶜ)] :=
    ⟨kpBlockMap U v S z, eventually_principal.mpr fun i hi => by
      rw [tail U z ⟨i,hi⟩]
      exact (z.2.2 ⟨i,hi⟩).property⟩
  refine (RestrictedProduct.continuous_inclusion (block_cofinite v S)).comp (f := f) ?_
  apply RestrictedProduct.continuous_rng_of_principal.mpr
  refine continuous_pi fun i => ?_
  change Continuous (fun z : D => kpBlockMap U v S z i)
  by_cases h : i ∈ Set.range v
  · obtain ⟨p,rfl⟩ := h
    simp_rw [selected]
    exact (continuous_apply p).comp continuous_fst
  by_cases e : i ∈ S
  · simp_rw [second U hd _ ⟨i,e⟩]
    exact (continuous_apply _).comp continuous_snd.fst
  simp_rw [tail U _ ⟨i,fun h' => h'.elim h e⟩]
  exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd.snd)

/-- The box obtained by imposing the level on the tail coordinates. -/
def box : Set R := {x | ∀ i : ↥((Set.range v ∪ S)ᶜ : Set I), x i.val ∈ U i.val}

omit [∀ i, TopologicalSpace (G i)] in
theorem mem_box (z : D) : kpBlockMap U v S z ∈ box U (v := v) (S := S) := by
  intro i
  rw [tail U z i]
  exact (z.2.2 i).property

omit [Finite P] [Finite S] in
theorem open_box (ho : ∀ i ∉ Set.range v ∪ S, IsOpen (U i : Set (G i))) :
    IsOpen (box U (v := v) (S := S)) := by
  let B (i : I) := if i ∈ Set.range v ∪ S then Set.univ else (U i : Set (G i))
  have he : box U (v := v) (S := S) = RestrictedProduct.coordinateBox B := by
    ext x
    constructor
    · intro hx i
      by_cases h : i ∈ Set.range v ∪ S
      · simp only [B, ite_eq_left h, Set.mem_univ]
      · simpa only [B, SetLike.mem_coe, ite_eq_right h] using hx ⟨i,h⟩
    · intro hx i
      simpa only [B, SetLike.mem_coe, ite_eq_right (show i.val ∉ Set.range v ∪ S from i.property)] using hx i.val
  rw [he]
  refine RestrictedProduct.isOpen_coordinateBox B (fun i => ?_) (Eventually.of_forall fun i => ?_)
  · dsimp [B]
    split
    · exact isOpen_univ
    · exact ho _ ‹_›
  · dsimp [B]
    split
    · exact Set.subset_univ _
    · exact Set.Subset.rfl

include hd in
/-- The inverse on the box just reads off the three blocks. -/
def chart : D ≃ₜ box U (v := v) (S := S) where
  toFun z := ⟨kpBlockMap U v S z, mem_box U z⟩
  invFun x := (fun p => x.val (v p), fun i => x.val i.val, fun i => ⟨x.val i.val, x.property i⟩)
  left_inv z := by
    refine Prod.ext (funext fun p => selected U z p) (Prod.ext (funext fun i => second U hd z i) ?_)
    exact funext fun i => Subtype.ext (tail U z i)
  right_inv x := by
    apply Subtype.ext
    apply RestrictedProduct.ext
    intro i
    by_cases h : i ∈ Set.range v
    · obtain ⟨p,rfl⟩ := h
      exact selected U _ p
    by_cases e : i ∈ S
    · exact second U hd _ ⟨i,e⟩
    exact tail U _ ⟨i,fun h' => h'.elim h e⟩
  continuous_toFun := (continuous U hd).subtype_mk _
  continuous_invFun := by
    have hc (i : I) : Continuous (fun x : box U (v := v) (S := S) => x.val i) :=
      (RestrictedProduct.continuous_eval i).comp continuous_subtype_val
    exact (continuous_pi fun p => hc (v p)).prodMk ((continuous_pi fun i => hc i.val).prodMk
      (continuous_pi fun i => (hc i.val).subtype_mk _))

include hd in
theorem isOpenMap (ho : ∀ i ∉ Set.range v ∪ S, IsOpen (U i : Set (G i))) :
    IsOpenMap (kpBlockMap U v S) :=
  (open_box U ho).isOpenMap_subtype_val.comp (chart U hd).isOpenMap

end kpBlockMap
end Langlands.KazhdanPatterson
