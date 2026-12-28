import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Invertibility of the pro-order in a coefficient field -/

namespace Langlands.Compact

universe u v w

/-- Every finite continuous quotient, given the discrete topology, has order a unit in `k`.
The test uses targets in the universe of `P`. The lemma `isUnit_card_of_surjective` removes
this restriction by identifying a quotient with the quotient by its kernel. -/
def InvertibleProOrder (k : Type u) [Field k] (P : Type v) [Group P] [TopologicalSpace P] : Prop :=
  ∀ (Q : Type v) [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
    (q : P →* Q), Continuous q → Function.Surjective q → IsUnit (Nat.card Q : k)

namespace InvertibleProOrder

variable {k : Type u} [Field k] {P : Type v} [Group P] [TopologicalSpace P]
  {Q : Type w} [Group Q] [TopologicalSpace Q]

/-- A divisor of an invertible order is invertible. -/
theorem isUnit_of_dvd {m n : ℕ} (h : m ∣ n) (hn : IsUnit (n : k)) : IsUnit (m : k) := by
  obtain ⟨a, rfl⟩ := h
  rw [Nat.cast_mul] at hn
  exact isUnit_of_dvd_unit (dvd_mul_right _ _) hn

omit [TopologicalSpace P] [TopologicalSpace Q] in
private theorem card_eq_index (q : P →* Q) (hs : Function.Surjective q) :
    Nat.card Q = q.ker.index :=
  (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hs).toEquiv).symm

/-- For finite groups it suffices to check the order of the group itself. -/
theorem of_isUnit_card (h : IsUnit (Nat.card P : k)) : InvertibleProOrder k P := by
  intro Q _ _ _ _ q _ hs
  rw [card_eq_index q hs]
  exact isUnit_of_dvd q.ker.index_dvd_card h

theorem of_charZero [CharZero k] : InvertibleProOrder k P := by
  intro Q _ _ _ _ _ _ _
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

theorem isUnit_card [DiscreteTopology P] [Finite P] (h : InvertibleProOrder k P) :
    IsUnit (Nat.card P : k) :=
  h P (MonoidHom.id P) continuous_id Function.surjective_id

/-- Sufficiency of the open normal subgroup test. -/
theorem of_isUnit_index_normal
    (h : ∀ N : Subgroup P, N.Normal → IsOpen (N : Set P) → IsUnit (N.index : k)) :
    InvertibleProOrder k P := by
  intro Q _ _ _ _ q hq hs
  rw [card_eq_index q hs]
  exact h q.ker inferInstance ((isOpen_discrete ({1} : Set Q)).preimage hq)

variable [IsTopologicalGroup P] [CompactSpace P]

theorem isUnit_card_quotient (h : InvertibleProOrder k P) (N : Subgroup P) [N.Normal]
    (hN : IsOpen (N : Set P)) : IsUnit (Nat.card (P ⧸ N) : k) := by
  let := N.quotient_finite_of_isOpen hN
  let := QuotientGroup.discreteTopology hN
  exact h _ (QuotientGroup.mk' N) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective N)

theorem iff_openNormal : InvertibleProOrder k P ↔
    ∀ N : OpenNormalSubgroup P, IsUnit (N.toSubgroup.index : k) := by
  refine ⟨fun h N => h.isUnit_card_quotient N.toSubgroup N.isOpen, fun h => ?_⟩
  exact of_isUnit_index_normal fun N hn ho => h ⟨⟨N, ho⟩, hn⟩

/-- Even a nonnormal open subgroup has invertible index. -/
theorem isUnit_index (h : InvertibleProOrder k P) (U : Subgroup P) (hU : IsOpen (U : Set P)) :
    IsUnit (U.index : k) := by
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (show IsClopen (U : Set P) from ⟨U.isClosed_of_isOpen hU, hU⟩) U.one_mem
  exact isUnit_of_dvd (Subgroup.index_dvd_of_le (show N.toSubgroup ≤ U from hN))
    (iff_openNormal.mp h N)

theorem iff_open : InvertibleProOrder k P ↔
    ∀ U : Subgroup P, IsOpen (U : Set P) → IsUnit (U.index : k) :=
  ⟨isUnit_index, fun h => of_isUnit_index_normal fun N _ => h N⟩

theorem isUnit_card_of_surjective [DiscreteTopology Q] (h : InvertibleProOrder k P)
    (q : P →* Q) (hq : Continuous q) (hs : Function.Surjective q) : IsUnit (Nat.card Q : k) := by
  rw [card_eq_index q hs]
  exact h.isUnit_index q.ker ((isOpen_discrete ({1} : Set Q)).preimage hq)

theorem of_surjective (h : InvertibleProOrder k P) (q : P →* Q) (hq : Continuous q)
    (hs : Function.Surjective q) : InvertibleProOrder k Q := by
  intro R _ _ _ _ f hf hfs
  exact h.isUnit_card_of_surjective (f.comp q) (hf.comp hq) (hfs.comp hs)

theorem of_continuousMulEquiv (h : InvertibleProOrder k P) (e : P ≃ₜ* Q) :
    InvertibleProOrder k Q :=
  h.of_surjective e.toMulEquiv.toMonoidHom e.continuous e.surjective

theorem quotient (h : InvertibleProOrder k P) (N : Subgroup P) [N.Normal] :
    InvertibleProOrder k (P ⧸ N) :=
  h.of_surjective (QuotientGroup.mk' N) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective N)

/-- In a profinite group the finite-quotient condition passes to every subgroup
with the induced topology, including all closed subgroups. -/
theorem subgroup [TotallyDisconnectedSpace P] [T2Space P] (h : InvertibleProOrder k P)
    (H : Subgroup P) : InvertibleProOrder k H := by
  apply of_isUnit_index_normal
  intro U _ hU
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hU
  have h1 : (1 : P) ∈ O := show (1 : H) ∈ Subtype.val ⁻¹' O from hOU.symm ▸ U.one_mem
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  have hle : N.toSubgroup.subgroupOf H ≤ U := by
    intro x hx
    change x ∈ (U : Set H)
    rw [← hOU]
    exact hN hx
  exact isUnit_of_dvd ((Subgroup.index_dvd_of_le hle).trans
    (Subgroup.relIndex_dvd_index_of_normal N.toSubgroup H)) (iff_openNormal.mp h N)

/-- The index of any open stabilizer is a unit, hence so is the size of its orbit. -/
theorem isUnit_card_orbit (h : InvertibleProOrder k P) {X : Type*} [MulAction P X]
    (x : X) (hx : IsOpen (MulAction.stabilizer P x : Set P)) :
    IsUnit (Nat.card (MulAction.orbit P x) : k) := by
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P x)]
  exact h.isUnit_index _ hx

/-- In an extension the two factors of each finite quotient order come from
an open subgroup of the kernel and an open subgroup of the quotient. -/
theorem of_extension (K : Subgroup P) [K.Normal] [CompactSpace K]
    (hK : InvertibleProOrder k K) (hQ : InvertibleProOrder k (P ⧸ K)) :
    InvertibleProOrder k P := by
  apply of_isUnit_index_normal
  intro N hn ho
  have hu : IsUnit (N.relIndex K : k) :=
    hK.isUnit_index (N.subgroupOf K) (ho.preimage continuous_subtype_val)
  have hv := hQ.isUnit_index (N.map (QuotientGroup.mk' K))
    (QuotientGroup.isOpenMap_coe (N := K) _ ho)
  rw [Subgroup.index_map, QuotientGroup.ker_mk',
    MonoidHom.range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective K),
    Subgroup.index_top, mul_one] at hv
  rw [← Subgroup.relIndex_mul_index (show N ≤ N ⊔ K from le_sup_left),
    Subgroup.relIndex_sup_left, Nat.cast_mul]
  exact hu.mul hv

end InvertibleProOrder
end Langlands.Compact
