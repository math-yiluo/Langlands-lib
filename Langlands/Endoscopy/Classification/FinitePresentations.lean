import Langlands.Endoscopy.Classification.TerminalLists
import Mathlib.Data.Fintype.Perm

/-! # Bounding all ordered presentations at one parameter -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Presentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- Ordered GL factors chosen with repetition from the support of the target,
with room in the target for each factor and its second copy. -/
abbrev Choices (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) :=
  Σ t : Fin ((B.P x).blocks.card / 2 + 1), Fin t.val → ↥(B.P x).blocks.toFinset

theorem twice_length (p : B.Presentation x) : 2 * p.t ≤ (B.P x).blocks.card := by
  have e := congrArg Multiset.card p.blocks_twice
  simp only [Multiset.card_add, glList, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin] at e
  omega

theorem block_mem (p : B.Presentation x) (j : Fin p.t) : p.gl j ∈ (B.P x).blocks := by
  rw [p.blocks_twice]
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩))

/-- Once the ordered list and residual key are fixed the domain of `places`
is fixed. Compare `places` with one equivalence for these finite types. -/
private def placementPerm {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) : Equiv.Perm β :=
  (Fintype.equivOfCardEq (Fintype.card_congr e).symm).trans e

private theorem placementPerm_injective {α β : Type*} [Fintype α] [Fintype β] :
    Function.Injective (placementPerm (α := α) (β := β)) := by
  intro e e' h
  let a : β ≃ α := Fintype.equivOfCardEq (Fintype.card_congr e).symm
  change a.trans e = a.trans e' at h
  exact ((a.trans_cancel_left _ _).mp h).trans ((a.trans_cancel_left _ _).mp rfl).symm

/-- The finite code retains the order of GL factors and the entire placement
of the residual and inserted good occurrences. -/
def code (p : B.Presentation x) : Choices B x × Equiv.Perm (B.P x).I :=
  (⟨⟨p.t,by have := p.twice_length; omega⟩,
    fun j => ⟨p.gl j,Multiset.mem_toFinset.mpr (p.block_mem j)⟩⟩,placementPerm p.places)

private def forget (c : Choices B x) : Σ n : ℕ, Fin n → B.C.Block :=
  ⟨c.1.val, fun j => (c.2 j).val⟩

theorem code_injective (ss : SemisimpleParameters K) (pres : ∀ y, B.Presents y) :
    Function.Injective (code (B := B) (x := x)) := by
  intro p q h
  have hs : (⟨p.t,p.gl⟩ : Σ n : ℕ, Fin n → B.C.Block) = ⟨q.t,q.gl⟩ :=
    congrArg (forget (B := B) (x := x)) (congrArg Prod.fst h)
  have hl : p.glList = q.glList :=
    congrArg (fun d : Σ n : ℕ, Fin n → B.C.Block => Finset.univ.val.map d.2) hs
  have hr := (reordered ss pres hl).1
  have hm : placementPerm p.places = placementPerm q.places := congrArg Prod.snd h
  clear hl h
  rcases p with ⟨y,hy,t,a,_,_,_,_,_,e,_,_⟩
  rcases q with ⟨z,hz,m,b,_,_,_,_,_,f,_,_⟩
  change y = z at hr
  subst z
  obtain ⟨ht,hab⟩ := Sigma.mk.inj hs
  change t = m at ht
  subst m
  have he : a = b := eq_of_heq hab
  subst b
  have hef : e = f := placementPerm_injective hm
  subst f
  rfl

theorem finite_presentations (ss : SemisimpleParameters K) (pres : ∀ y, B.Presents y) :
    Finite (B.Presentation x) := Finite.of_injective _ (code_injective ss pres)

theorem card_bound (ss : SemisimpleParameters K) (pres : ∀ y, B.Presents y) :
    Nat.card (B.Presentation x) ≤
      (∑ t : Fin ((B.P x).blocks.card / 2 + 1), (B.P x).blocks.toFinset.card ^ t.val) *
        (Fintype.card (B.P x).I).factorial := by
  have h := Nat.card_le_card_of_injective _ (code_injective (x := x) ss pres)
  rw [Nat.card_eq_fintype_card (α := Choices B x × Equiv.Perm (B.P x).I),
    Fintype.card_prod, Fintype.card_perm] at h
  simpa only [Choices,Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using h

end Langlands.Endoscopy.Classification.PacketTable.Presentation
