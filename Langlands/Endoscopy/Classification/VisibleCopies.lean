import Langlands.Endoscopy.Classification.CopyProducts

/-! # Finite rows from the visible parents of a discrete spectrum -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.SimpleLifts
open Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o n m z

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}
    {I : Type n} {U : Type m}

/-- Strip away parts with zero outside multiplicity. The remaining parents
may have more than one auxiliary label, with separate integer counts. -/
structure VisibleCopies (A : Assembly T) (mult : I → ℕ) (U : Type m) where
  factors : I → A.ConnectedTuple
  count : I → U →₀ ℕ
  active : {i | count i ≠ 0}.Finite
  above : ∀ i, count i ≠ 0 → A.Above (factors i)

namespace VisibleCopies

/-- One way to establish finiteness without bounding the full Hecke fibre.
Each nonzero outside multiplicity must be detected by at least one of a
finite list of summable weighted trace series with a uniform gap there. -/
theorem finite_of_tests (count : I → U →₀ ℕ) {J : Type z} [Finite J]
    (χ : J → I → ℂ) (ε : J → ℝ) (hε : ∀ j, 0 < ε j) (hs : ∀ j, Summable (χ j))
    (hd : ∀ i, count i ≠ 0 → ∃ j, ε j ≤ ‖χ j i‖) : {i | count i ≠ 0}.Finite := by
  have h (j : J) : {i | ε j ≤ ‖χ j i‖}.Finite := by
    have ht : ∀ᶠ i in cofinite, ‖χ j i‖ < ε j :=
      (hs j).tendsto_cofinite_zero.norm.eventually (gt_mem_nhds (by simpa using hε j))
    exact (mem_cofinite.mp ht).subset fun i hi => not_lt.mpr (show ε j ≤ ‖χ j i‖ from hi)
  exact (Set.finite_iUnion h).subset fun i hi => Set.mem_iUnion.mpr (hd i hi)

variable {A : Assembly T} {mult : I → ℕ} (S : VisibleCopies A mult U)

abbrev Parent := ↥S.active.toFinset
abbrev Index := Σ i : S.Parent, ↥(S.count i.val).support

def family : CopyFamily A U where
  I := S.Index
  factors j := S.factors j.1.val
  aux j := j.2.val
  weight j := mult j.1.val * S.count j.1.val j.2.val

theorem present (j : S.family.I) : A.Above (S.family.factors j) :=
  S.above j.1.val (S.active.mem_toFinset.mp j.1.property)

theorem ext {j j' : S.Index} (hi : j.1.val = j'.1.val) (hu : j.2.val = j'.2.val) : j = j' := by
  obtain ⟨i,k⟩ := j
  obtain ⟨i',k'⟩ := j'
  have h : i = i' := Subtype.ext hi
  subst i'
  have hk : k = k' := Subtype.ext hu
  rw [hk]

/-- Forget the zero parents in an individual character expansion. -/
theorem sum (i : I) (f : I → U → ℂ) :
    (∑ j : S.Index, if i = j.1.val then (S.count j.1.val j.2.val : ℂ) * f j.1.val j.2.val else 0) =
      ∑ u ∈ (S.count i).support, (S.count i u : ℂ) * f i u := by
  rw [Fintype.sum_sigma]
  by_cases h : S.count i = 0
  · rw [h, Finsupp.support_zero, Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro j _
    have hn : i ≠ j.val := by
      rintro rfl
      exact (show S.count j.val ≠ 0 from S.active.mem_toFinset.mp j.property) h
    simp only [hn, ite_false, Finset.sum_const_zero]
  · let j : S.Parent := ⟨i,S.active.mem_toFinset.mpr h⟩
    rw [Fintype.sum_eq_single j]
    · simp only [j, ite_true]
      exact Finset.sum_coe_sort _ (fun u => (S.count i u : ℂ) * f i u)
    · intro j' hj'
      have hn : i ≠ j'.val := fun he => hj' (Subtype.ext he.symm)
      simp only [hn, ite_false, Finset.sum_const_zero]

/-- A reflection on the parent spectrum preserves multiplicities and the
entire outside count, including its zero locus. Conjugacy is needed only
on the active parents. -/
structure Flip (v : T.V) (F : ((T.aux v).table.group (T.aux v).key).Reflection) where
  perm : Equiv.Perm I
  involutive : Function.Involutive perm
  weight : ∀ i, mult (perm i) = mult i
  count : ∀ i, S.count (perm i) = S.count i
  main : ∀ i, S.count i ≠ 0 → S.factors (perm i) none = S.factors i none
  away : ∀ i, S.count i ≠ 0 → ∀ w, w ≠ v → S.factors (perm i) (some w) = S.factors i (some w)
  conjugate : ∀ i, S.count i ≠ 0 → let L := (T.aux v).table.group (T.aux v).key
                                   Nonempty (Representation.Equiv
                                     (L.onIdentity.model (S.factors (perm i) (some v))).representation
                                     ((L.onIdentity.model (S.factors i (some v))).representation.comp
                                       F.c.toMulEquiv.toMonoidHom))

namespace Flip
variable {S} {v : T.V} {F : ((T.aux v).table.group (T.aux v).key).Reflection} (Q : S.Flip v F)

def act (j : S.Index) : S.Index :=
  ⟨⟨Q.perm j.1.val, S.active.mem_toFinset.mpr (show S.count (Q.perm j.1.val) ≠ 0 by
      rw [Q.count]; exact S.active.mem_toFinset.mp j.1.property)⟩,
    ⟨j.2.val, by change j.2.val ∈ (S.count (Q.perm j.1.val)).support
                 rw [Q.count]; exact j.2.property⟩⟩

theorem act_twice : Function.Involutive Q.act := fun j => S.ext (Q.involutive j.1.val) rfl

def lift : S.family.Flip v F where
  perm := ⟨Q.act,Q.act,Q.act_twice,Q.act_twice⟩
  involutive := Q.act_twice
  weight j := by
    change mult (Q.perm j.1.val) * S.count (Q.perm j.1.val) j.2.val =
      mult j.1.val * S.count j.1.val j.2.val
    rw [Q.weight, Q.count]
  aux _ := rfl
  main j := Q.main _ (S.active.mem_toFinset.mp j.1.property)
  away j := Q.away _ (S.active.mem_toFinset.mp j.1.property)
  conjugate j := Q.conjugate _ (S.active.mem_toFinset.mp j.1.property)

end Flip
end VisibleCopies
end Langlands.Endoscopy.Classification.PacketTable.SimpleLifts
