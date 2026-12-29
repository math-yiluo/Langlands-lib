import Langlands.Stabilization.Geometric.Descent.InvariantBlockBasis
import Langlands.Stabilization.Geometric.Descent.GermTransport
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Detecting the full semisimple block on pairs of matching tests -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {I : Type*}

/-- Finite detection of a single distribution by other distributions.
The index type and the test space can both be infinite. -/
theorem mem_span_iff_finite_tests (v : I → Module.Dual ℂ V) (a : Module.Dual ℂ V) :
    a ∈ Submodule.span ℂ (Set.range v) ↔
      ∃ s : Finset I, ∀ f : V, (∀ i ∈ s, v i f = 0) → a f = 0 := by
  constructor
  · intro ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact ⟨{i}, fun f h => h i (Finset.mem_singleton_self _)⟩
    | zero => exact ⟨∅, fun _ _ => rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨s, hs⟩ := ha
      obtain ⟨t, ht⟩ := hb
      refine ⟨s ∪ t, fun f h => ?_⟩
      rw [LinearMap.add_apply, hs f (fun i hi => h i (Finset.mem_union_left _ hi)),
        ht f (fun i hi => h i (Finset.mem_union_right _ hi)), add_zero]
    | smul z a _ ha =>
      obtain ⟨s, hs⟩ := ha
      exact ⟨s, fun f h => by rw [LinearMap.smul_apply, hs f h, smul_zero]⟩
  · rintro ⟨s, hs⟩
    let W := Submodule.span ℂ (v '' (s : Set I))
    have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image v)
    suffices ha : a ∈ W from Submodule.span_mono (Set.image_subset_range v _) ha
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), Submodule.mem_dualAnnihilator]
    exact fun f hf => hs f fun i hi =>
      (Submodule.mem_dualCoannihilator f).mp hf _ (Submodule.subset_span (Set.mem_image_of_mem v hi))

end Linear

namespace JordanSlice

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {x : Q.ComponentPoints S (q.indicesAt S j)} {Z : GlobalCentralTorus H}
    {ζ : Z.Character} {U : GeometricTests ζ S} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    {p : χ.Part S} {c : χ.SS S}

/-- The finite lists may vary with the individual distribution being tested. -/
structure TestSpan (J : JordanSlice d χ ζ) (A : DistributionBasis χ S T)
    (D : DistributionBasis ζ S U) (p : χ.Part S) (c : χ.SS S) : Prop where
  ambient : ∀ i : ↥(A.blockLabels p c), ∃ s : Finset ↥(D.ΓunipAt k),
    ∀ (f : T.space) (t : U.space), J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t →
      (∀ b ∈ s, D.invariant b.val t = 0) → A.partForm p i.val f = 0
  descendant : ∀ b : ↥(D.ΓunipAt k), ∃ s : Finset ↥(A.blockLabels p c),
    ∀ (f : T.space) (t : U.space), J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t →
      (∀ i ∈ s, A.partForm p i.val f = 0) → D.invariant b.val t = 0

variable (R : J.GermTransport A D .ordinary)

theorem GermTransport.testSpan_iff :
    J.TestSpan A D p c ↔ Submodule.span ℂ (Set.range R.ordinary) = A.blockSpace p c := by
  let v : ↥(A.blockLabels p c) → Module.Dual ℂ T.space := fun i => A.partForm p i.val
  have hv : A.blockSpace p c = Submodule.span ℂ (Set.range v) := by
    rw [DistributionBasis.blockSpace, Set.image_eq_range]
  have he (b : ↥(D.ΓunipAt k)) {f : T.space} {t : U.space}
      (ht : J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t) :
      R.ordinary b f = D.invariant b.val t := R.transport_eval _ ht
  rw [hv]
  constructor
  · intro h
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨b, rfl⟩
      obtain ⟨s, hs⟩ := h.descendant b
      refine (mem_span_iff_finite_tests v _).mpr ⟨s, fun f hf => ?_⟩
      obtain ⟨t, ht⟩ := R.exists_test f
      exact (he b ht).trans (hs f t ht hf)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      obtain ⟨s, hs⟩ := h.ambient i
      refine (mem_span_iff_finite_tests R.ordinary _).mpr ⟨s, fun f hf => ?_⟩
      obtain ⟨t, ht⟩ := R.exists_test f
      exact hs f t ht fun b hb => (he b ht).symm.trans (hf b hb)
  · intro h
    constructor
    · intro i
      have hi : v i ∈ Submodule.span ℂ (Set.range R.ordinary) := by
        rw [h]
        exact Submodule.subset_span (Set.mem_range_self _)
      obtain ⟨s, hs⟩ := (mem_span_iff_finite_tests R.ordinary _).mp hi
      exact ⟨s, fun f t ht hf => hs f fun b hb => (he b ht).trans (hf b hb)⟩
    · intro b
      have hb : R.ordinary b ∈ Submodule.span ℂ (Set.range v) := by
        rw [← h]
        exact Submodule.subset_span (Set.mem_range_self _)
      obtain ⟨s, hs⟩ := (mem_span_iff_finite_tests v _).mp hb
      exact ⟨s, fun f t ht hf => (he b ht).symm.trans (hs f hf)⟩

end JordanSlice
end Langlands.Stabilization.Geometric.Descent
