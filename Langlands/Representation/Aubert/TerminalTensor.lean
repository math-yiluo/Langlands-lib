import Langlands.Representation.Aubert.TerminalPresentation
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # Projecting the terminal quotient of a product diagram to the tensor of the quotients -/

noncomputable section
open Finset
open scoped TensorProduct
universe uI uJ uK uA uB uC uX uY uZ

namespace Langlands.Aubert.CutComplex

variable {ι : Type uI} {κ : Type uJ} {η : Type uK} [LinearOrder ι] [LinearOrder κ]
    [LinearOrder η]

/-- Two consecutive ordered sets of cuts covering the combined index. -/
structure SplitOrder (ι : Type uI) (κ : Type uJ) (η : Type uK)
    [LinearOrder ι] [LinearOrder κ] [LinearOrder η] where
  l : ι ↪o η
  r : κ ↪o η
  lt : ∀ i j, l i < r j
  cover : ∀ a, (∃ i, l i = a) ∨ (∃ j, r j = a)

namespace SplitOrder
variable (e : SplitOrder ι κ η)

def join (s : Finset ι) (t : Finset κ) : Finset η :=
  s.map e.l.toEmbedding ∪ t.map e.r.toEmbedding

theorem mono {s s' : Finset ι} {t t' : Finset κ} (hs : s ⊆ s') (ht : t ⊆ t') :
    e.join s t ⊆ e.join s' t' := union_subset_union (map_subset_map.mpr hs) (map_subset_map.mpr ht)

variable (s : Finset ι) (t : Finset κ)

@[simp] theorem mem_l (i : ι) : e.l i ∈ e.join s t ↔ i ∈ s := by
  change e.l.toEmbedding i ∈ e.join s t ↔ _
  rw [join, mem_union, mem_map' (f := e.l.toEmbedding), or_iff_left]
  rintro h
  obtain ⟨j,_,hj⟩ := mem_map.mp h
  exact (e.lt i j).ne hj.symm

@[simp] theorem mem_r (j : κ) : e.r j ∈ e.join s t ↔ j ∈ t := by
  change e.r.toEmbedding j ∈ e.join s t ↔ _
  rw [join, mem_union, mem_map' (f := e.r.toEmbedding), or_iff_right]
  rintro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact (e.lt i j).ne hi

theorem insert_l (i : ι) : e.join (insert i s) t = insert (e.l i) (e.join s t) := by
  simp [join, map_insert, insert_union]

theorem insert_r (j : κ) : e.join s (insert j t) = insert (e.r j) (e.join s t) := by
  simp [join, map_insert, union_insert]

private theorem disj : Disjoint (s.map e.l.toEmbedding) (t.map e.r.toEmbedding) := by
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨i,_,rfl⟩ := mem_map.mp ha
  obtain ⟨j,_,hj⟩ := mem_map.mp hb
  exact (e.lt i j).ne hj.symm

@[simp] theorem card : (e.join s t).card = s.card + t.card := by
  rw [join, card_union_of_disjoint (e.disj s t), card_map, card_map]

private theorem sign_prod {α : Type*} [LinearOrder α] (u : Finset α) (a : α) :
    sign u a = ∏ b ∈ u, if b < a then (-1 : ℂ) else 1 := by
  rw [sign, position, ← prod_const, prod_filter]

theorem sign_l (i : ι) : sign (e.join s t) (e.l i) = sign s i := by
  rw [sign_prod, sign_prod, join, prod_union (e.disj s t), prod_map, prod_map]
  simp [fun j => (e.lt i j).not_gt]

theorem sign_r (j : κ) : sign (e.join s t) (e.r j) = (-1 : ℂ) ^ s.card * sign t j := by
  rw [sign_prod, sign_prod, join, prod_union (e.disj s t), prod_map, prod_map]
  simp [fun i => e.lt i j]

variable [Fintype ι] [Fintype κ] [Fintype η]

def indices : Finset ι × Finset κ ≃ Finset η :=
  Equiv.ofBijective (fun p => e.join p.1 p.2) <| by
    constructor
    · rintro ⟨s,t⟩ ⟨u,v⟩ h
      change e.join s t = e.join u v at h
      apply Prod.ext
      · exact Finset.ext fun i => by change i ∈ s ↔ i ∈ u; rw [← e.mem_l s t i, h, e.mem_l]
      · exact Finset.ext fun j => by change j ∈ t ↔ j ∈ v; rw [← e.mem_r s t j, h, e.mem_r]
    · intro u
      refine ⟨(univ.filter fun i => e.l i ∈ u, univ.filter fun j => e.r j ∈ u), ?_⟩
      ext a
      rcases e.cover a with ⟨i,rfl⟩ | ⟨j,rfl⟩ <;> simp

def edges : (↥(univ \ s) ⊕ ↥(univ \ t)) ≃ ↥(univ \ e.join s t) :=
  Equiv.ofBijective (Sum.elim
    (fun i => ⟨e.l i.val, by simpa using (mem_sdiff.mp i.property).2⟩)
    (fun j => ⟨e.r j.val, by simpa using (mem_sdiff.mp j.property).2⟩)) <| by
    constructor
    · rintro (i|j) (i'|j') h
      · exact congrArg Sum.inl (Subtype.ext (e.l.injective (congrArg Subtype.val h)))
      · exact ((e.lt i.val j'.val).ne (congrArg Subtype.val h)).elim
      · exact ((e.lt i'.val j.val).ne (congrArg Subtype.val h.symm)).elim
      · exact congrArg Sum.inr (Subtype.ext (e.r.injective (congrArg Subtype.val h)))
    · rintro ⟨a,ha⟩
      rcases e.cover a with ⟨i,rfl⟩ | ⟨j,rfl⟩
      · exact ⟨Sum.inl ⟨i, by simpa using ha⟩, rfl⟩
      · exact ⟨Sum.inr ⟨j, by simpa using ha⟩, rfl⟩

end SplitOrder

namespace Diagram

variable (A : Diagram.{uI,uA} ι) (B : Diagram.{uJ,uB} κ) (C : Diagram.{uK,uC} η)

/-- A termwise tensor decomposition of a cut diagram, compatible with the quotient maps. -/
structure TensorComparison where
  order : SplitOrder ι κ η
  equiv : ∀ s t, A.Obj s ⊗[ℂ] B.Obj t ≃ₗ[ℂ] C.Obj (order.join s t)
  natural : ∀ {s s' : Finset ι} {t t' : Finset κ} (hs : s ⊆ s') (ht : t ⊆ t') x y,
    C.map (order.mono hs ht) (equiv s t (x ⊗ₜ[ℂ] y)) =
      equiv s' t' (A.map hs x ⊗ₜ[ℂ] B.map ht y)

variable {A B C} [Fintype ι] [Fintype κ]
    {X : Type uX} [AddCommGroup X] [Module ℂ X]
    {Y : Type uY} [AddCommGroup Y] [Module ℂ Y]
    {Z : Type uZ} [AddCommGroup Z] [Module ℂ Z] {i j : ℕ}

theorem map_congr_target (f : ∀ s, C.Obj s →ₗ[ℂ] Z) {s t u : Finset η} (h : t = u)
    (ht : s ⊆ t) (hu : s ⊆ u) (x : C.Obj s) : f t (C.map ht x) = f u (C.map hu x) := by
  subst u
  rfl

namespace TensorComparison
variable (E : TensorComparison A B C) (P : A.Presentation i X) (Q : B.Presentation j Y)

/-- Project each term to the two terminal quotients after splitting its index. -/
def project : ∀ u, C.Obj u →ₗ[ℂ] X ⊗[ℂ] Y :=
  Equiv.piCongrLeft (fun u => C.Obj u →ₗ[ℂ] X ⊗[ℂ] Y) E.order.indices fun p =>
    (TensorProduct.map (P.gen p.1) (Q.gen p.2)).comp (E.equiv p.1 p.2).symm.toLinearMap

variable (s : Finset ι) (t : Finset κ) (x : A.Obj s) (y : B.Obj t)

theorem project_apply :
    E.project P Q (E.order.join s t) (E.equiv s t (x ⊗ₜ[ℂ] y)) =
      P.gen s x ⊗ₜ[ℂ] Q.gen t y := by
  have he : E.project P Q (E.order.join s t) =
      (TensorProduct.map (P.gen s) (Q.gen t)).comp (E.equiv s t).symm.toLinearMap :=
    Equiv.piCongrLeft_apply_apply (fun u => C.Obj u →ₗ[ℂ] X ⊗[ℂ] Y) E.order.indices
      (fun p => (TensorProduct.map (P.gen p.1) (Q.gen p.2)).comp
        (E.equiv p.1 p.2).symm.toLinearMap) (s,t)
  rw [he, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul]

private theorem project_zero (u : Finset η) (hu : u.card ≠ i + j) : E.project P Q u = 0 := by
  obtain ⟨⟨s,t⟩,rfl⟩ := E.order.indices.surjective u
  change (E.order.join s t).card ≠ _ at hu
  rw [SplitOrder.card] at hu
  change E.project P Q (E.order.join s t) = 0
  ext z
  obtain ⟨w,rfl⟩ := (E.equiv s t).surjective z
  induction w using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add]
  | tmul x y =>
    change E.project P Q (E.order.join s t) (E.equiv s t (x ⊗ₜ[ℂ] y)) = 0
    rw [project_apply]
    by_cases hs : s.card = i
    · rw [Q.gen_zero (show t.card ≠ j by omega), LinearMap.zero_apply, TensorProduct.tmul_zero]
    · rw [P.gen_zero hs, LinearMap.zero_apply, TensorProduct.zero_tmul]

variable [Fintype η]

private theorem project_outgoing_tmul :
    C.outgoing (E.project P Q) (E.order.join s t) (E.equiv s t (x ⊗ₜ[ℂ] y)) = 0 := by
  suffices C.outgoing (E.project P Q) (E.order.join s t) (E.equiv s t (x ⊗ₜ[ℂ] y)) =
      (A.outgoing P.gen s x ⊗ₜ[ℂ] Q.gen t y) +
        (-1 : ℂ) ^ s.card • (P.gen s x ⊗ₜ[ℂ] B.outgoing Q.gen t y) by
    rw [this, P.relation, Q.relation, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      smul_zero, add_zero]
  unfold outgoing
  rw [← Equiv.sum_comp (E.order.edges s t), Fintype.sum_sum_type, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, Finset.smul_sum]
  congr 1
  · apply sum_congr rfl
    intro a _
    change sign (insert (E.order.l a.val) _) (E.order.l a.val) •
      E.project P Q _ (C.map (subset_insert (E.order.l a.val) _) _) = _
    rw [map_congr_target _ (E.order.insert_l s t a.val).symm _
      (E.order.mono (subset_insert a.val s) (Finset.Subset.refl t)),
      E.natural (subset_insert a.val s) (Finset.Subset.refl t),
      project_apply, B.map_refl, LinearMap.id_apply, ← E.order.insert_l, E.order.sign_l,
      TensorProduct.smul_tmul']
  · apply sum_congr rfl
    intro b _
    change sign (insert (E.order.r b.val) _) (E.order.r b.val) •
      E.project P Q _ (C.map (subset_insert (E.order.r b.val) _) _) = _
    rw [map_congr_target _ (E.order.insert_r s t b.val).symm _
      (E.order.mono (Finset.Subset.refl s) (subset_insert b.val t)),
      E.natural (Finset.Subset.refl s) (subset_insert b.val t),
      project_apply, A.map_refl, LinearMap.id_apply, ← E.order.insert_r, E.order.sign_r,
      mul_smul, TensorProduct.tmul_smul]

private theorem project_outgoing (u : Finset η) (z : C.Obj u) :
    C.outgoing (E.project P Q) u z = 0 := by
  obtain ⟨⟨s,t⟩,h⟩ := E.order.indices.surjective u
  change E.order.join s t = u at h
  subst u
  obtain ⟨w,rfl⟩ := (E.equiv s t).surjective z
  induction w using TensorProduct.inductionOn with
  | tmul x y => exact E.project_outgoing_tmul P Q s t x y
  | add _ _ ha hb =>
    unfold outgoing at *
    simp only [map_add, smul_add, sum_add_distrib, ha, hb, add_zero]

/-- The canonical projection onto the tensor product of terminal quotients is onto.
No bound on the nonzero degrees of the two factors is needed. -/
theorem exists_surjection (R : C.Presentation (i+j) Z) :
    ∃ L : Z →ₗ[ℂ] X ⊗[ℂ] Y, Function.Surjective L ∧ ∀ s t x y,
      L (R.gen _ (E.equiv s t (x ⊗ₜ[ℂ] y))) = P.gen s x ⊗ₜ[ℂ] Q.gen t y := by
  obtain ⟨L,hL⟩ := R.exists_desc (E.project P Q) (E.project_zero P Q) (E.project_outgoing P Q)
  have h : ∀ s t x y, L (R.gen _ (E.equiv s t (x ⊗ₜ[ℂ] y))) =
      P.gen s x ⊗ₜ[ℂ] Q.gen t y := fun s t x y => (hL _ _).trans (E.project_apply P Q s t x y)
  refine ⟨L, ?_, h⟩
  intro z
  change z ∈ LinearMap.range L
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => exact Submodule.add_mem _ ha hb
  | tmul x y =>
    obtain ⟨a,rfl⟩ := P.surj x
    obtain ⟨b,rfl⟩ := Q.surj y
    rw [← univ_sum_single a, ← univ_sum_single b, map_sum, map_sum, TensorProduct.sum_tmul]
    apply Submodule.sum_mem
    intro s _
    rw [TensorProduct.tmul_sum]
    apply Submodule.sum_mem
    intro t _
    rw [← P.gen_single, ← Q.gen_single]
    exact ⟨_, h _ _ _ _⟩

end TensorComparison
end Diagram
end Langlands.Aubert.CutComplex
