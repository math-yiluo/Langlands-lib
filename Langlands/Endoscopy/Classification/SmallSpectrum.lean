import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # An order-three operator conjugate to its inverse in dimension at most three -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Module Module.End Polynomial
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Conditions satisfied by the images of a diagonal element of order three
and a Weyl representative under a representation of SL₂. -/
structure CubicPair (T W : Module.End ℂ V) : Prop where
  cube : T ^ 3 = 1
  nontrivial : T ≠ 1
  injective : Function.Injective W
  flip : T * W = W * T ^ 2

namespace CubicPair
variable {T W : Module.End ℂ V} (p : CubicPair T W)
include p

theorem spans : ⨆ μ : ℂ, T.eigenspace μ = ⊤ := by
  have hs : T.IsSemisimple := by
    apply isSemisimple_of_squarefree_aeval_eq_zero
      (X_pow_sub_one_separable_iff.mpr (by norm_num : (↑(3 : ℕ) : ℂ) ≠ 0)).squarefree
    simp [p.cube]
  exact hs.iSup_eigenspace_eq_top

/-- A nonidentity operator has a nontrivial weight. -/
theorem exists_weight : ∃ μ : ℂ, μ ≠ 1 ∧ T.HasEigenvalue μ := by
  by_contra! h
  apply p.nontrivial
  apply sub_eq_zero.mp
  rw [← LinearMap.ker_eq_top]
  apply top_unique
  rw [← p.spans]
  refine iSup_le fun μ => ?_
  by_cases e : μ = 1
  · subst μ
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, mem_eigenspace_iff.mp hx, one_smul, one_apply,
      sub_self]
  · have he : T.eigenspace μ = ⊥ := not_not.mp (h μ e)
    rw [he]
    exact bot_le

/-- The Weyl representative carries a nontrivial weight into a distinct one. -/
theorem pair {μ : ℂ} (hne : μ ≠ 1) (hv : T.HasEigenvalue μ) :
    μ ^ 2 ≠ 1 ∧ μ ^ 2 ≠ μ ∧ finrank ℂ (T.eigenspace μ) ≤ finrank ℂ (T.eigenspace (μ ^ 2)) := by
  obtain ⟨x,hx⟩ := hv.exists_hasEigenvector
  have h3 : μ ^ 3 = 1 := by
    apply smul_left_injective ℂ hx.2
    change μ ^ 3 • x = (1 : ℂ) • x
    rw [← hx.pow_apply, p.cube, one_apply, one_smul]
  have nz : μ ≠ 0 := by rintro rfl; simp at h3
  refine ⟨fun e => hne ?_, fun e => hne ?_, ?_⟩
  · rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, e, one_mul] at h3
    exact h3
  · apply mul_right_cancel₀ nz
    rw [one_mul, ← sq, e]
  · have hw : ∀ v ∈ T.eigenspace μ, W v ∈ T.eigenspace (μ ^ 2) := by
      intro v h
      rw [mem_eigenspace_iff, ← Module.End.mul_apply, p.flip, Module.End.mul_apply, sq,
        Module.End.mul_apply, mem_eigenspace_iff.mp h, map_smul, mem_eigenspace_iff.mp h,
        map_smul, map_smul, sq, mul_smul]
    exact LinearMap.finrank_le_finrank_of_injective (f := W.restrict hw)
      (fun _ _ e => Subtype.ext (p.injective (congrArg (fun z : T.eigenspace (μ ^ 2) => z.val) e)))

omit p in
private lemma disjoint_sup_of_independent {ι α : Type*} [CompleteLattice α] {F : ι → α}
    (ind : iSupIndep F) {a b c : ι} (hb : b ≠ a) (hc : c ≠ a) :
    Disjoint (F a) (F b ⊔ F c) := by
  apply (ind a).mono_right
  apply sup_le
  · exact le_iSup₂_of_le b hb le_rfl
  · exact le_iSup₂_of_le c hc le_rfl

/-- All weight spaces, including the fixed space, have dimension at most one. -/
theorem simple (dim : finrank ℂ V ≤ 3) (μ : ℂ) : finrank ℂ (T.eigenspace μ) ≤ 1 := by
  have ind := T.eigenspaces_iSupIndep
  by_cases h : μ = 1
  · subst μ
    obtain ⟨a,ha,hv⟩ := p.exists_weight
    obtain ⟨ha2,ne,le⟩ := p.pair ha hv
    have hp : 0 < finrank ℂ (T.eigenspace a) := Nat.pos_of_ne_zero fun e =>
      hv ((Submodule.finrank_eq_zero (R := ℂ)).mp e)
    have dis : Disjoint (T.eigenspace 1) (T.eigenspace a ⊔ T.eigenspace (a ^ 2)) :=
      disjoint_sup_of_independent ind ha ha2
    have sum := Submodule.finrank_add_finrank_le_of_disjoint dis
    have eq := Submodule.finrank_sup_add_finrank_inf_eq (T.eigenspace a) (T.eigenspace (a ^ 2))
    have dj : Disjoint (T.eigenspace a) (T.eigenspace (a ^ 2)) := ind.pairwiseDisjoint ne.symm
    rw [dj.eq_bot, finrank_bot, add_zero] at eq
    omega
  · by_cases hv : T.HasEigenvalue μ
    · obtain ⟨_,ne,le⟩ := p.pair h hv
      have dj : Disjoint (T.eigenspace (μ ^ 2)) (T.eigenspace μ) := ind.pairwiseDisjoint ne
      have sum := Submodule.finrank_add_finrank_le_of_disjoint dj
      omega
    · have he : T.eigenspace μ = ⊥ := not_not.mp hv
      rw [(Submodule.finrank_eq_zero (R := ℂ)).mpr he]
      exact Nat.zero_le _

/-- Two operators commuting with the cubic operator commute with each other. -/
theorem centralizer (dim : finrank ℂ V ≤ 3) {A B : Module.End ℂ V}
    (ha : Commute T A) (hb : Commute T B) : Commute A B := by
  change A * B = B * A
  apply sub_eq_zero.mp
  rw [← LinearMap.ker_eq_top]
  apply top_unique
  rw [← p.spans]
  refine iSup_le fun μ v hv => ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Module.End.mul_apply,
    Module.End.mul_apply]
  by_cases h : v = 0
  · simp [h]
  have hd : finrank ℂ (T.eigenspace μ) = 1 := by
    have hn : finrank ℂ (T.eigenspace μ) ≠ 0 := fun e =>
      h (by rw [← Submodule.mem_bot (R := ℂ), ← (Submodule.finrank_eq_zero (R := ℂ)).mp e]; exact hv)
    exact le_antisymm (p.simple dim μ) (Nat.pos_of_ne_zero hn)
  have scalar (C : Module.End ℂ V) (hc : Commute T C) : ∃ c : ℂ, C v = c • v := by
    have mem : C v ∈ T.eigenspace μ := by
      rw [mem_eigenspace_iff, ← Module.End.mul_apply, hc.eq, Module.End.mul_apply,
        mem_eigenspace_iff.mp hv, map_smul]
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hd hv h] at mem
    exact (Submodule.mem_span_singleton.mp mem).imp fun _ e => e.symm
  obtain ⟨a,ea⟩ := scalar A ha
  obtain ⟨b,eb⟩ := scalar B hb
  rw [ea,eb,map_smul,map_smul,ea,eb,smul_comm]

end CubicPair
end Langlands.Endoscopy.Classification
