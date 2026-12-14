import Langlands.Global.HermitianFiniteDisintegration

/-! # Finite frame tests as sums over lattice cosets -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory Module Langlands.Shimura Set Filter Topology
open scoped TensorProduct Pointwise Classical

namespace Langlands.Global.WeilSiegel

open RationalLattice

section Topology

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

private theorem open_periods {S : Set G} (hc : IsCompact S) (ho : IsOpen S) :
    ∃ H : AddSubgroup G, IsOpen (H : Set G) ∧ ∀ x ∈ S, ∀ y ∈ H, y + x ∈ S := by
  let H : AddSubgroup G := {
    carrier := {y | ∀ x, y + x ∈ S ↔ x ∈ S}
    zero_mem' := by simp
    add_mem' := by
      intro y z hy hz x
      rw [add_assoc, hy, hz]
    neg_mem' := by
      intro y hy x
      simpa using (hy (-y + x)).symm }
  refine ⟨H, ?_, fun x hx y hy => (hy x).mpr hx⟩
  obtain ⟨U, V, hu, _, hu0, hv, he⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : G))) hc (ho.preimage (continuous_fst.add continuous_snd))
    (by rintro ⟨y, x⟩ ⟨rfl : y = 0, hx⟩; simpa using hx)
  have h0 := hu.mem_nhds (hu0 (mem_singleton (0 : G)))
  apply H.isOpen_of_mem_nhds (g := 0)
  refine mem_of_superset (inter_mem h0 (continuous_neg.continuousAt.preimage_mem_nhds
    (by simpa using h0))) ?_
  intro y hy x
  constructor
  · intro hx
    have h : -y + (y + x) ∈ S := he (a := (-y, y + x)) ⟨hy.2, hv hx⟩
    simpa using h
  · exact fun hx => he (a := (y, x)) ⟨hy.1, hv hx⟩

private theorem multiple_into_open (K H : AddSubgroup G) (hc : IsCompact (K : Set G))
    (ho : IsOpen (H : Set G)) : ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ K, n • x ∈ H := by
  let U := H.addSubgroupOf K
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : Finite (K ⧸ U) := U.quotient_finite_of_isOpen (ho.preimage continuous_subtype_val)
  refine ⟨Nat.card (K ⧸ U), Nat.card_pos.ne', fun x hx => ?_⟩
  change Nat.card (K ⧸ U) • (⟨x, hx⟩ : K) ∈ U
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
  exact card_nsmul_eq_zero'

end Topology

variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : T2Space Bf := by
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  exact T2Space.of_injective_continuous e.injective
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)

/-- The additive subgroup whose underlying set is the finite lattice box. -/
def frameBoxGroup (L : Submodule ℤ B) : AddSubgroup Xf :=
  let U := completedIntegralLattice L
  U.prod (U.prod U)

private theorem scaled_completion (L : Submodule ℤ B) [Submodule.IsLattice ℚ L]
    (n : ℕ) (hn : n ≠ 0) :
    let u := Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn)
    (completedIntegralLattice (u • L) : Set Bf) ⊆
      (fun x : Bf => n • x) '' (completedIntegralLattice L : Set Bf) := by
  intro u
  refine closure_minimal ?_ (((isCompact_isOpen_completedIntegralLattice L).1.image
    (continuous_const_smul n)).isClosed)
  rintro _ ⟨y, hy, rfl⟩
  change ∃ x ∈ L, (n : ℚ) • x = y at hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨(1 : Af) ⊗ₜ[ℚ] x, subset_closure ⟨x, hx, rfl⟩, ?_⟩
  change n • ((1 : Af) ⊗ₜ[ℚ] x) = (1 : Af) ⊗ₜ[ℚ] ((n : ℚ) • x)
  rw [Nat.cast_smul_eq_nsmul, TensorProduct.tmul_smul]

/-- A compact open subset of the finite frame space has a full lattice box of periods. -/
theorem exists_frameBox_periods {S : Set Xf} (hc : IsCompact S) (ho : IsOpen S) :
    ∃ L : Submodule ℤ B, Submodule.IsLattice ℚ L ∧
      ∀ x ∈ S, ∀ y ∈ frameBox L, y + x ∈ S := by
  obtain ⟨H, hH, hp⟩ := open_periods hc ho
  let e := finBasis ℚ B
  let L := Submodule.span ℤ (range e)
  let : Submodule.IsLattice ℚ L := ⟨Submodule.fg_span (finite_range e),
    eq_top_iff.mpr (e.span_eq.ge.trans (Submodule.span_mono Submodule.subset_span))⟩
  obtain ⟨n, hn, hm⟩ := multiple_into_open (frameBoxGroup L) H (frameBox_compact_open L).1 hH
  let u := Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn)
  refine ⟨u • L, inferInstance, fun x hx y hy => hp x hx y ?_⟩
  obtain ⟨y₁, y₂, y₃⟩ := y
  obtain ⟨z₁, h₁, rfl⟩ := scaled_completion L n hn hy.1
  obtain ⟨z₂, h₂, rfl⟩ := scaled_completion L n hn hy.2.1
  obtain ⟨z₃, h₃, rfl⟩ := scaled_completion L n hn hy.2.2
  exact hm (z₁, z₂, z₃) ⟨h₁, h₂, h₃⟩

/-- One finite sum, with one term per coset, works for every real factor. -/
theorem compactOpenFrameTest_eq_sum {S : Set Xf} (hc : IsCompact S) (ho : IsOpen S) :
    ∃ L : Submodule ℤ B, Submodule.IsLattice ℚ L ∧ ∃ t : Finset Xf,
      ∀ φ : SchwartzMap X ℂ, compactOpenFrameTest S φ =
        fun z => ∑ y ∈ t, shiftedFrameTest (frameBoxTest L φ) (0, -y) z := by
  obtain ⟨L, hL, hp⟩ := exists_frameBox_periods hc ho
  let U := frameBoxGroup L
  let q : Xf → Xf ⧸ U := QuotientAddGroup.mk
  let : DiscreteTopology (Xf ⧸ U) := QuotientAddGroup.discreteTopology
    (show IsOpen (U : Set Xf) from (frameBox_compact_open L).2)
  have hf : (q '' S).Finite := (hc.image (show Continuous q from
    QuotientAddGroup.continuous_mk)).finite_of_discrete
  let r : Xf ⧸ U → Xf := Quotient.out
  have hr (i : Xf ⧸ U) : q (r i) = i := Quotient.out_eq i
  have he (i : Xf ⧸ U) (x : Xf) : -r i + x ∈ frameBox L ↔ i = q x := by
    change -r i + x ∈ U ↔ _
    rw [← QuotientAddGroup.eq, show QuotientAddGroup.mk (r i) = i from hr i]
  have hs (x : Xf) : q x ∈ q '' S ↔ x ∈ S := by
    refine ⟨?_, fun hx => mem_image_of_mem q hx⟩
    rintro ⟨y, hy, hyx⟩
    have h : -y + x ∈ U := QuotientAddGroup.eq.mp hyx
    simpa [add_comm, add_left_comm, add_assoc] using hp y hy _ h
  refine ⟨L, hL, hf.toFinset.image r, fun φ => ?_⟩
  funext z
  rw [Finset.sum_image (Function.LeftInverse.injective hr).injOn]
  simp only [shiftedFrameTest, frameBoxTest, compactOpenFrameTest, indicator, mem_preimage,
    Prod.snd_add, Prod.fst_add, zero_add, Function.comp_apply, he]
  by_cases hz : z.2 ∈ S
  · rw [ite_eq_left hz, Finset.sum_eq_single_of_mem (q z.2) (hf.mem_toFinset.mpr ((hs _).mpr hz))]
    · simp
    · intro i _ hi
      exact ite_eq_right hi
  · rw [ite_eq_right hz]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right (fun (hiq : i = q z.2) => hz ((hs _).mp (hiq ▸ hf.mem_toFinset.mp hi)))

variable (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ) [IsSimpleRing B]

/-- Absolute phase convergence on boxes extends to all compact open finite factors. -/
theorem hasCompactOpenPhaseSums_of_boxes (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (ht : ∀ L : Submodule ℤ B, [Submodule.IsLattice ℚ L] → IsFrameFourierBox b σ a L) :
    HasCompactOpenPhaseSums σ a b := by
  intro S hc ho φ _
  obtain ⟨L, hL, t, he⟩ := compactOpenFrameTest_eq_sum hc ho
  rw [he]
  exact HasSummableFramePhases.sum b σ a t _ fun y =>
    (ht L).summable_shift b σ a ha hσ hdiv φ (0, -y)

end Langlands.Global.WeilSiegel
