import Langlands.Representation.RealReductive.VermaGramFrame
import Langlands.Representation.RealReductive.CompactCartanSignedPartitions

/-! # Inertia indexed by multiset partitions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Module Filter
open scoped ComplexConjugate

variable {M : Type*} [AddCommGroup M] (P : Set M) (δ : M)

/-- Words of a fixed total weight in the given alphabet. -/
abbrev WeightWords := {w : List P // (w.map Subtype.val).sum = δ}

variable {P δ}

theorem exists_weightWord (m : Partitions P δ) :
    ∃ w : WeightWords P δ, ((w.val.map Subtype.val) : Multiset M) = m.val := by
  let w : List P := m.val.toList.attach.map fun a => ⟨a.val,
    m.property.1 _ (Multiset.mem_toList.mp a.property)⟩
  have he : w.map Subtype.val = m.val.toList := by simp [w, List.map_map, Function.comp_def]
  exact ⟨⟨w, by rw [he, Multiset.sum_toList, m.property.2]⟩, by simp [he]⟩

omit [AddCommGroup M] in
private theorem prod_sign (ε : M → ℤ) (he : ∀ a, ε a = 1 ∨ ε a = -1) (m : Multiset M) :
    (m.map ε).prod = 1 ∨ (m.map ε).prod = -1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => rcases he a with h | h <;> rcases ih with g | g <;> simp [h, g]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Restrict both arguments of the Hermitian pairing. -/
def restrictPairing (B : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (U : Submodule ℂ W) :
    U →ₗ[ℂ] U →ₗ⋆[ℂ] ℂ where
  toFun x := (B x.val).comp U.subtype
  map_add' x y := by ext z; simp
  map_smul' a x := by ext z; simp

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {V : X → Type*}
    [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]
    {l : Filter X} [l.NeBot] {ε : M → ℤ} {B : ∀ t, V t →ₗ[ℂ] V t →ₗ⋆[ℂ] ℂ}
    {x : ∀ t, V t} {E F : ∀ t, P → Module.End ℂ (V t)}

set_option maxHeartbeats 600000 in
theorem GramOperators.partition_inertia (h : GramOperators l (fun i : P => ε i.val) B x E F)
    (he : ∀ a, ε a = 1 ∨ ε a = -1) (δ : M) [Finite (Partitions P δ)]
    (U : ∀ t, Submodule ℂ (V t)) [∀ t, FiniteDimensional ℂ (U t)]
    (hd : ∀ t, finrank ℂ (U t) = Nat.card (Partitions P δ))
    (hs : ∀ t, Submodule.span ℂ (Set.range fun w : WeightWords P δ =>
      wordOp (E t) w.val (x t)) = U t)
    (hn : ∀ t y, y ∈ U t → (∀ z ∈ U t, B t y z = 0) → y = 0) (t : X) :
    HasInertia (restrictPairing (B t) (U t)) (signedPartitions ε P δ) := by
  classical
  let := Fintype.ofFinite (Partitions P δ)
  choose r hr using fun m : Partitions P δ => exists_weightWord m
  let v : WeightWords P δ → ∀ t, U t := fun w t =>
    ⟨wordOp (E t) w.val (x t), by rw [← hs]; exact Submodule.subset_span (Set.mem_range_self w)⟩
  have hf : WordFrame (fun t => restrictPairing (B t) (U t)) v l (fun i : P => ε i.val)
      Subtype.val r (fun m => (m.val.map ε).prod) := by
    constructor
    · intro u
      apply Submodule.map_injective_of_injective (U u).subtype_injective
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
      exact hs u
    · exact fun i j => h.entry i.val j.val
    · intro u
      rw [hd, Nat.card_eq_fintype_card]
    · intro i j hij
      apply Subtype.ext
      rw [← hr i, ← hr j, ← Multiset.map_coe, ← Multiset.map_coe]
      exact congrArg (Multiset.map (Subtype.val : P → M)) hij
    · intro m
      refine ⟨prod_sign ε he m.val, ?_⟩
      rw [← hr m, Multiset.map_coe, Multiset.prod_coe, List.map_map]
      rfl
  rw [signedPartitions, finsum_eq_sum_of_fintype]
  exact hf.inertia (fun u y z => h.hermitian u y.val z.val)
    (fun u y hy => Subtype.ext (hn u y.val y.property (fun z hz => hy ⟨z, hz⟩))) t

end Langlands.RealReductive.Zuckerman
