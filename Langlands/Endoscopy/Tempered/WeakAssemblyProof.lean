import Langlands.Endoscopy.Tempered.WeakAssembly

/-! # Localization and induction of the indexed generic sum -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization
open Parameter Parameter.GlobalGL Parameter.LocalKind Real.RestrictedTrace

universe i u w
variable {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]

private theorem mem_assemble {B : Type u} {m : I → ℕ} {b : I → B} {x : B} :
    x ∈ assemble b m ↔ ∃ a, m a ≠ 0 ∧ x = b a := by
  simp only [assemble, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and,
    Multiset.mem_replicate]

private theorem count_assemble {B : Type u} {b : I → B} (h : Function.Injective b)
    (m : I → ℕ) (a : I) : (assemble b m).count (b a) = m a := by
  rw [assemble, Multiset.count_bind]
  change (∑ j : I, Multiset.count (b a) (Multiset.replicate (m j) (b j))) = _
  simp [Multiset.count_replicate, h.eq_iff]

namespace LocalData.Simple
variable {D : LocalData I W} {C : CuspidalData.{u}} (A : D.Simple C)

private theorem inj : Function.Injective A.entry := by
  intro a b h
  let loc (x : Block C.Class) : Block (LocalLabel nonarchimedean W) :=
    ⟨x.m, A.component x.m x.label, x.n⟩
  apply D.distinct
  simpa only [loc, entry, A.atU] using congrArg loc h

private theorem fixed_entry (a : I) : dualBlock C (A.entry a) = A.entry a := by
  simp only [dualBlock, entry, A.fixed]

private theorem dual_sum (m : I → ℕ) : dual C (assemble A.entry m) = assemble A.entry m := by
  simp only [dual, assemble, Multiset.map_bind, Multiset.map_replicate, A.fixed_entry]

private theorem at_u (m : I → ℕ) :
    localize A.component (assemble A.entry m) = assemble D.block m := by
  simp only [localize, assemble, Multiset.map_bind, Multiset.map_replicate, entry, block, A.atU]

private theorem deg : degree A.param = D.N := by
  simp only [degree, param, assemble, Multiset.map_bind, Multiset.map_replicate,
    Multiset.sum_bind, Multiset.sum_replicate, smul_eq_mul, Block.degree, entry,
    show ((1 : ℕ+) : ℕ) = 1 from rfl, mul_one]
  exact D.total

private theorem recovers (b : Block C.Class) : b ∈ A.param ↔ ∃ a, A.entry a = b := by
  rw [param, mem_assemble]
  exact exists_congr fun a => by simp [(D.positive a).ne', eq_comm]

private theorem rem_eq (a : I) : D.rem a = D.mult a % 2 := by
  have := D.split a
  have := D.discrete a
  omega

private theorem resid : Elliptic C A.residual := by
  constructor
  · rw [Multiset.nodup_iff_count_le_one]
    intro b
    by_cases hb : b ∈ A.residual
    · obtain ⟨a, _, rfl⟩ := mem_assemble.mp hb
      rw [residual, count_assemble A.inj]
      exact D.discrete a
    · simp [Multiset.count_eq_zero_of_notMem hb]
  · intro b hb
    obtain ⟨a, _, rfl⟩ := mem_assemble.mp hb
    exact A.fixed_entry a

private theorem induction_sum : A.param = A.glPart + dual C A.glPart + A.residual := by
  rw [param, glPart, residual, A.dual_sum]
  simp only [assemble, ← Multiset.bind_add]
  apply Multiset.bind_congr
  intro a _
  rw [D.split, two_mul, Multiset.replicate_add, Multiset.replicate_add]

private theorem family (s : FormalSum C.Class) :
    Generated (C := C) A.param s ↔ ∃ m : I → ℕ, assemble A.entry m = s := by
  constructor
  · intro hs
    refine ⟨fun a => s.count (A.entry a), ?_⟩
    apply Multiset.ext.mpr
    intro b
    by_cases hb : b ∈ A.param
    · obtain ⟨a, rfl⟩ := (A.recovers b).mp hb
      exact count_assemble A.inj _ a
    · have h₁ : b ∉ s := fun h => hb (hs b h)
      have h₂ : b ∉ assemble A.entry (fun a => s.count (A.entry a)) := by
        intro h
        obtain ⟨a, _, h⟩ := mem_assemble.mp h
        exact hb ((A.recovers b).mpr ⟨a,h.symm⟩)
      rw [Multiset.count_eq_zero_of_notMem h₁, Multiset.count_eq_zero_of_notMem h₂]
  · rintro ⟨m, rfl⟩ b hb
    obtain ⟨a, _, rfl⟩ := mem_assemble.mp hb
    exact (A.recovers _).mpr ⟨a,rfl⟩

end LocalData.Simple

theorem weakAssembly : WeakAssemblyStatement.{i,u,w} := by
  intro I _ W _ _ D C A
  refine ⟨A.inj, A.deg, ?_, A.dual_sum _, count_assemble A.inj _, ?_, ?_, ?_, ?_, A.resid,
    A.induction_sum, A.at_u _, A.at_u _, A.at_u _, A.recovers, A.family, A.at_u⟩
  · intro b hb
    obtain ⟨a, rfl⟩ := (A.recovers b).mp hb
    rfl
  · intro b hb h
    obtain ⟨a, rfl⟩ := (A.recovers b).mp hb
    rw [LocalData.Simple.param, count_assemble A.inj]
    exact D.parity a (by simpa only [LocalData.Simple.entry, A.correct] using h)
  · intro a
    rw [LocalData.Simple.glPart, count_assemble A.inj]
    have := D.discrete a
    have := D.split a
    omega
  · intro a
    rw [LocalData.Simple.residual, count_assemble A.inj]
    exact LocalData.Simple.rem_eq a
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_assemble.mp hb
    rw [LocalData.Simple.entry, A.correct]
    by_contra hn
    obtain ⟨k, hk⟩ := D.parity a hn
    have := D.discrete a
    have := D.split a
    omega

end Langlands.Endoscopy.Tempered.WeakGlobalization
