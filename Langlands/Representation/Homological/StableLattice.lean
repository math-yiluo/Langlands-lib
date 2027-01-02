import Langlands.Representation.Homological.FlagDimension

/-! # Compact open subgroups stable under a contraction -/

open Filter Topology
open scoped Pointwise

universe u

namespace Langlands.SmoothRep.Flag

/-- Uniform contraction on compact sets. -/
def Contracts (E : Type u) [AddCommGroup E] [TopologicalSpace E]
    {T : Type u} [Group T] [DistribMulAction T E] (t : T) : Prop :=
  ∀ C : Set E, IsCompact C → ∀ U ∈ 𝓝 (0 : E), ∀ᶠ n : ℕ in atTop, ∀ x ∈ C, t ^ n • x ∈ U

/-- Only stability under a single scaling is required of a lattice. -/
def StableLattice (E : Type u) [AddCommGroup E] [TopologicalSpace E]
    {T : Type u} [Group T] [DistribMulAction T E] (t : T) :=
  {L : AddSubgroup E // IsOpen (L : Set E) ∧ IsCompact (L : Set E) ∧ t • L ≤ L}

namespace StableLattice

variable {E : Type u} [AddCommGroup E] [TopologicalSpace E]
  {T : Type u} [Group T] [DistribMulAction T E] {t : T}

instance : LE (StableLattice E t) := ⟨fun x y => x.val ≤ y.val⟩
instance : LT (StableLattice E t) := ⟨fun x y => x.val < y.val⟩

omit [TopologicalSpace E] in
theorem scale_sup (s : T) (L M : AddSubgroup E) : s • (L ⊔ M) = s • L ⊔ s • M := by
  exact AddSubgroup.map_sup L M ((DistribMulAction.toAddMonoidEnd T E) s)

variable [IsTopologicalAddGroup E]

instance : Max (StableLattice E t) where
  max x y := ⟨x.val ⊔ y.val, by
    apply AddSubgroup.isOpen_of_mem_nhds (g := (0 : E))
    exact mem_of_superset (x.property.1.mem_nhds x.val.zero_mem)
      (show x.val ≤ x.val ⊔ y.val from le_sup_left), by
    have h : (↑(x.val ⊔ y.val) : Set E) = (x.val : Set E) + (y.val : Set E) := by
      ext z
      exact AddSubgroup.mem_sup
    rw [h]
    exact x.property.2.1.add y.property.2.1, by
    rw [scale_sup]
    exact sup_le_sup x.property.2.2 y.property.2.2⟩

instance : SemilatticeSup (StableLattice E t) :=
  Function.Injective.semilatticeSup (fun x : StableLattice E t => x.val)
    Subtype.val_injective .rfl .rfl (fun _ _ => rfl)

variable [ContinuousConstSMul T E]

/-- Shrink a lattice by one step. -/
def scale (x : StableLattice E t) : StableLattice E t :=
  ⟨t • x.val, x.property.1.smul t, x.property.2.1.smul t,
    AddSubgroup.pointwise_smul_le_pointwise_smul_iff.mpr x.property.2.2⟩

omit [IsTopologicalAddGroup E] in
theorem iterate_scale (n : ℕ) (x : StableLattice E t) :
    (scale^[n] x).val = t ^ n • x.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_smul, ← ih]
    rfl

theorem shrink (ht : Contracts E t) : Shrink (scale (E := E) (t := t)) where
  le x := x.property.2.2
  sup x y := Subtype.ext (scale_sup t x.val y.val)
  small x y := by
    filter_upwards [ht _ x.property.2.1 _ (y.property.1.mem_nhds y.val.zero_mem)] with n hn
    change (scale^[n] x).val ≤ y.val
    rw [iterate_scale]
    rintro z ⟨w, hw, rfl⟩
    exact hn w hw

omit [ContinuousConstSMul T E] in
theorem rel_ne_zero (x : StableLattice E t) (U : AddSubgroup E) (hU : IsCompact (U : Set E)) :
    x.val.relIndex U ≠ 0 := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have := AddSubgroup.quotient_finite_of_isOpen (x.val.addSubgroupOf U)
    (AddSubgroup.addSubgroupOf_isOpen U x.val x.property.1)
  exact AddSubgroup.index_ne_zero_of_finite (H := x.val.addSubgroupOf U)

/-- The index of one scaling step is independent of the lattice. -/
noncomputable def stepIndex (x : StableLattice E t) : ℕ := (t • x.val).relIndex x.val

omit [ContinuousConstSMul T E] in
theorem stepIndex_eq_of_le (x y : StableLattice E t) (h : x ≤ y) :
    stepIndex x = stepIndex y := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (rel_ne_zero x _ y.property.2.1))
  unfold stepIndex
  rw [AddSubgroup.relIndex_mul_relIndex _ _ _ x.property.2.2 h, Nat.mul_comm,
    ← AddSubgroup.relIndex_pointwise_smul t x.val y.val,
    AddSubgroup.relIndex_mul_relIndex _ _ _
      (AddSubgroup.pointwise_smul_le_pointwise_smul_iff.mpr h) y.property.2.2]

omit [ContinuousConstSMul T E] in
theorem stepIndex_eq (x y : StableLattice E t) : stepIndex x = stepIndex y :=
  (stepIndex_eq_of_le x (x ⊔ y) le_sup_left).trans (stepIndex_eq_of_le y _ le_sup_right).symm

omit [ContinuousConstSMul T E] in
theorem length_le_relIndex (U : AddSubgroup E) (hU : IsCompact (U : Set E))
    (x : StableLattice E t) (l : List (StableLattice E t)) (hs : (x :: l).Pairwise (· ≤ ·))
    (hd : (x :: l).Nodup) (hu : ∀ y ∈ x :: l, y.val ≤ U) :
    (x :: l).length ≤ x.val.relIndex U := by
  induction l generalizing x with
  | nil => exact Nat.pos_of_ne_zero (rel_ne_zero x U hU)
  | cons y l ih =>
    obtain ⟨hxy, hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hneq, hd⟩ := List.nodup_cons.mp hd
    have h : x ≤ y := hxy y (by simp)
    have h₁ : x.val.relIndex y.val ≠ 1 := fun he =>
      hneq (List.mem_cons.mpr (.inl (le_antisymm h (AddSubgroup.relIndex_eq_one.mp he))))
    have h₂ : 2 ≤ x.val.relIndex y.val := by
      have := rel_ne_zero x y.val y.property.2.1
      omega
    have ih' := ih y hs hd (fun z hz => hu z (List.mem_cons_of_mem _ hz))
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ h (hu y (by simp))]
    have := Nat.mul_le_mul h₂ ih'
    simp only [List.length_cons] at *
    omega

theorem length_le (z : StableLattice E t) (l : List (StableLattice E t))
    (hs : l.Pairwise (Near scale)) (hd : l.Nodup) : l.length ≤ stepIndex z := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons x l =>
    rw [stepIndex_eq z x]
    have hu : ∀ y ∈ x :: l, y.val ≤ t⁻¹ • x.val := by
      intro y hy
      apply (AddSubgroup.pointwise_smul_le_pointwise_smul_iff (a := t)).mp
      rw [smul_inv_smul]
      rcases List.mem_cons.mp hy with rfl | hy
      · exact y.property.2.2
      · exact ((List.pairwise_cons.mp hs).1 y hy).2
    have hb := length_le_relIndex _ (x.property.2.1.smul t⁻¹) x l
      (hs.imp (fun h => h.1)) hd hu
    rw [← AddSubgroup.relIndex_pointwise_smul t, smul_inv_smul] at hb
    exact hb

end StableLattice
end Langlands.SmoothRep.Flag
