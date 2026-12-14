import Langlands.Representation.RealReductive.VermaGramPartitions
import Langlands.Representation.RealReductive.CompactCartanRootPlane
import Langlands.Representation.RealReductive.CompactCartanSingularSimpleRoot

/-! # Root vectors for the invariant Hermitian Gram matrix -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "L" => R.complexLieAlgebra
local notation "W" => 𝔱 →ₗ[ℝ] ℂ

/-- Positive root vectors with the commutator sign for the Hermitian adjoint. -/
structure IsGramRootFamily (E : Δ → L) : Prop where
  mem : ∀ i, E i ∈ R.cartanRootSpace 𝔱 i.val
  ne : ∀ i, E i ≠ 0
  bracket : ∀ i, ∃ a : ℝ, 0 < R.vermaRootSign i.val * a ∧
    ⁅-R.complexLieConj (E i), E i⁆ = (-Complex.I * (a : ℂ)) ⊗ₜ[ℝ]
      (R.corootVector 𝔱 i.val : R.lieAlgebra)

private theorem exists_signed_plane (ht : R.IsCompactCartan 𝔱) {α : W} (ha : R.IsRoot 𝔱 α) :
    ∃ X Y : R.lieAlgebra, X ≠ 0 ∧ 0 < R.vermaRootSign α * R.lieAlgebraTraceForm X X ∧
      (∀ Z : 𝔱, ⁅(Z : R.lieAlgebra), X⁆ = -(α Z).im • Y ∧
        ⁅(Z : R.lieAlgebra), Y⁆ = (α Z).im • X) ∧
      ⁅X, Y⁆ = R.lieAlgebraTraceForm X X • (R.corootVector 𝔱 α : R.lieAlgebra) := by
  by_cases hk : R.IsCompactRoot 𝔱 α
  · obtain ⟨X, Y, ⟨hx, _, hx0, h, hb⟩, _⟩ := R.exists_isCompactCartanRootPlane ht.1
      ⟨ha, (compactCartanRootNegation R 𝔱 ht α ha).1⟩ hk
    refine ⟨X, Y, hx0, ?_, h, hb⟩
    simp only [vermaRootSign, ite_eq_left hk, Int.cast_neg, Int.cast_one, neg_one_mul,
      R.lieAlgebraTraceForm_apply, regularTrace_apply]
    exact R.neg_traceForm_self_pos hx hx0
  · obtain ⟨X, Y, hx, _, hx0, h, hb⟩ := R.exists_isNoncompactCartanRootPlane ht ha hk
    refine ⟨X, Y, hx0, ?_, h, hb⟩
    have hp := R.dagger_isPositive (X : A) (fun he => hx0 (Subtype.ext he))
    rw [R.mem_pSpace.mp hx] at hp
    simpa [vermaRootSign, hk, R.lieAlgebraTraceForm_apply, regularTrace_apply] using hp

private theorem exists_gram_root (ht : R.IsCompactCartan 𝔱) {α : W} (ha : R.IsRoot 𝔱 α) :
    ∃ E ∈ R.cartanRootSpace 𝔱 α, E ≠ 0 ∧ ∃ a : ℝ, 0 < R.vermaRootSign α * a ∧
      ⁅-R.complexLieConj E, E⁆ = (-Complex.I * (a : ℂ)) ⊗ₜ[ℝ]
        (R.corootVector 𝔱 α : R.lieAlgebra) := by
  obtain ⟨X, Y, hx, hp, h, hb⟩ := R.exists_signed_plane ht ha
  let E : L := (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y
  refine ⟨E, ?_, ?_, 2 * R.lieAlgebraTraceForm X X, by linarith, ?_⟩
  · apply (R.mem_cartanRootSpace 𝔱).mpr
    intro Z
    have he : α Z = ((α Z).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [(compactCartanRootNegation R 𝔱 ht α ha).1 Z]
    dsimp only [E]
    rw [lie_add (show L from (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)), LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul, one_mul, (h Z).1, (h Z).2, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      Complex.real_smul, Complex.real_smul, Complex.ofReal_neg, mul_one,
      smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_one, he, mul_assoc, Complex.I_mul_I, mul_neg_one, add_comm]
    simp
  · intro hn
    have h' := congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hn
    exact hx (by simpa [E] using h')
  · have hyx : ⁅Y, X⁆ = -⁅X, Y⁆ := by rw [← lie_skew]
    dsimp only [E]
    rw [map_add, complexLieConj_tmul, complexLieConj_tmul, map_one, Complex.conj_I,
      TensorProduct.neg_tmul, ← sub_eq_add_neg, neg_lie, sub_lie, lie_add, lie_add,
      lie_self, lie_self, zero_add, add_zero, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, hyx, one_mul, mul_one, TensorProduct.tmul_neg,
      sub_neg_eq_add, ← TensorProduct.add_tmul, ← TensorProduct.neg_tmul, hb,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    ring

theorem exists_gramRootFamily (ht : R.IsCompactCartan 𝔱) (hd : R.IsPositiveSystem 𝔱 Δ) :
    ∃ E : Δ → L, R.IsGramRootFamily E := by
  choose E hm hn hb using fun i : Δ => R.exists_gram_root ht
    (IsPositiveSystem.isRoot R 𝔱 hd i.property)
  exact ⟨E, hm, hn, hb⟩

namespace IsGramRootFamily

variable {R} {E : Δ → R.complexLieAlgebra} (h : R.IsGramRootFamily E) (ht : R.IsCompactCartan 𝔱)
    (hd : R.IsPositiveSystem 𝔱 Δ)
include h ht hd

theorem span (i : Δ) : R.cartanRootSpace 𝔱 i.val = ℂ ∙ E i :=
  eq_span_singleton_of_mem_of_finrank_eq_one
    (R.finrank_cartanRootSpace_eq_one ht.isThetaStableCartan
      (IsPositiveSystem.isRoot R 𝔱 hd i.property)) (h.mem i) (h.ne i)

theorem lowering_mem (i : Δ) : -R.complexLieConj (E i) ∈ R.cartanRootSpace 𝔱 (-i.val) :=
  Submodule.neg_mem _ (complexLieConj_mem_cartanRootSpace_neg (R := R) (𝔥 := 𝔱)
    (compactCartanRootNegation R 𝔱 ht i.val (IsPositiveSystem.isRoot R 𝔱 hd i.property)).1
    (h.mem i))

theorem lowering_span (i : Δ) : R.cartanRootSpace 𝔱 (-i.val) = ℂ ∙ -R.complexLieConj (E i) := by
  have hn : -R.complexLieConj (E i) ≠ 0 := by
    intro he
    apply h.ne i
    rw [← complexLieConj_complexLieConj (E i), neg_eq_zero.mp he, map_zero]
  exact eq_span_singleton_of_mem_of_finrank_eq_one
    (R.finrank_cartanRootSpace_eq_one ht.isThetaStableCartan
      (compactCartanRootNegation R 𝔱 ht i.val (IsPositiveSystem.isRoot R 𝔱 hd i.property)).2)
    (h.lowering_mem ht hd i) hn

theorem mixed (i j : Δ) (hne : i ≠ j) :
    ∃ (a : ℂ) (k : Δ), ⁅-R.complexLieConj (E i), E j⁆ = a • E k ∨
      ⁅-R.complexLieConj (E i), E j⁆ = a • -R.complexLieConj (E k) := by
  by_cases hz : ⁅-R.complexLieConj (E i), E j⁆ = 0
  · exact ⟨0, i, .inl (by rw [hz, zero_smul])⟩
  have hm := R.lie_mem_cartanRootSpace_add (h.lowering_mem ht hd i) (h.mem j)
  have hr : R.IsRoot 𝔱 (-i.val + j.val) := by
    refine ⟨?_, (Submodule.ne_bot_iff _).mpr ⟨_, hm, hz⟩⟩
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr (fun he => hne (Subtype.ext he.symm))
  rcases R.mem_or_neg_mem_of_isPositiveSystem ht hd hr with hp | hp
  · rw [h.span ht hd ⟨_, hp⟩] at hm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨a, ⟨_, hp⟩, .inl ha.symm⟩
  · have hs := h.lowering_span ht hd ⟨_, hp⟩
    simp only [neg_neg] at hs
    rw [hs] at hm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨a, ⟨_, hp⟩, .inr ha.symm⟩

end IsGramRootFamily
end Langlands.RealReductive.RealReductiveGroup
