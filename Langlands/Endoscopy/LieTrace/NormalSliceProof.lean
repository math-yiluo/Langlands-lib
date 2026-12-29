import Langlands.Endoscopy.LieTrace.NormalSlice
import Langlands.Endoscopy.LieTrace.IntegralSl2WeightsProof
import Langlands.Endoscopy.LieTrace.RankJumpProof
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Lifting nonpositive weight vectors from the normal quotient -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open Module LieAlgebra Langlands.Algebra Polynomial
open scoped _root_.Topology
universe u v

namespace Sl2Weights
variable {k : Type u} [Field k] [CharZero k] {V : Type v} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {E B H : End k V}

/-- Every strictly positive integral weight space lies in the raising image. -/
theorem positive_mem_range (hEB : E * B = B * E + H) (hHE : H * E = E * H + (2 : k) • E)
    {m : ℤ} (hm : 0 < m) {x : V} (hx : H x = (m : k) • x) : x ∈ E.range := by
  obtain ⟨r, hr⟩ := raise_nilpotent hHE
  have h := aeval_sl2NormalWeightPolynomial_mem_range hEB hHE
    (show (E ^ r) x = 0 by rw [hr]; rfl)
  rw [End.aeval_apply_of_mem_apply_eq_smul hx] at h
  have hn : (sl2NormalWeightPolynomial k r).eval (m : k) ≠ 0 := by
    rw [sl2NormalWeightPolynomial, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [eval_add, eval_X, eval_C]
    exact_mod_cast (show m + (i : ℤ) ≠ 0 by omega)
  simpa only [inv_smul_smul₀ hn] using E.range.smul_mem ((sl2NormalWeightPolynomial k r).eval (m : k))⁻¹ h

/-- Select a basis of the cokernel from the images of nonpositive weight
vectors and use the chosen lifts to split the quotient. -/
theorem normal_basis (hEB : E * B = B * E + H) (hHE : H * E = E * H + (2 : k) • E)
    (hHB : H * B = B * H - (2 : k) • B) :
    ∃ W : Submodule k V, IsCompl E.range W ∧
      ∃ (b : Basis (Fin (finrank k W)) k W) (m : Fin (finrank k W) → ℕ),
        ∀ i, H (b i : V) = (-(m i : k)) • (b i : V) := by
  classical
  let P := E.range
  let S := {q : V ⧸ P | ∃ (m : ℕ) (x : V), H x = (-(m : k)) • x ∧ P.mkQ x = q}
  have hspan : ⊤ ≤ Submodule.span k S := by
    intro q _
    obtain ⟨x, rfl⟩ := P.mkQ_surjective q
    have hx : x ∈ ⨆ m : ℤ, H.eigenspace (m : k) := by
      rw [integralSl2Weights E B H hEB hHE hHB]; trivial
    refine Submodule.iSup_induction _ (motive := fun v => P.mkQ v ∈ Submodule.span k S) hx ?_
      (by rw [map_zero]; exact Submodule.zero_mem _) ?_
    · intro m v hv
      have heig := End.mem_eigenspace_iff.mp hv
      by_cases hm : 0 < m
      · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr
          (positive_mem_range hEB hHE hm heig)]
        exact Submodule.zero_mem _
      · refine Submodule.subset_span ⟨(-m).toNat, v, ?_, rfl⟩
        rw [heig, show (-(((-m).toNat : ℕ) : k)) = (m : k) by
          exact_mod_cast (show -(((-m).toNat : ℕ) : ℤ) = m by omega)]
    · intro v w hv hw
      rw [map_add]
      exact Submodule.add_mem _ hv hw
  let b := Basis.ofSpan hspan
  have hb (i) : ∃ (m : ℕ) (x : V), H x = (-(m : k)) • x ∧ P.mkQ x = b i :=
    Basis.ofSpan_subset hspan ⟨i, rfl⟩
  choose m x hmx using hb
  let s := b.constr k x
  have hsec : P.mkQ.comp s = LinearMap.id := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, show s (b i) = x i from b.constr_basis _ _ i]
    exact (hmx i).2
  have hs (q) : P.mkQ (s q) = q := LinearMap.congr_fun hsec q
  let e := LinearEquiv.ofInjective s (Function.LeftInverse.injective (g := P.mkQ) hs)
  have hcompl : IsCompl P s.range := by
    rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff]
    constructor
    · rintro _ hv ⟨q, rfl⟩
      have hq : q = 0 := (hs q).symm.trans ((Submodule.Quotient.mk_eq_zero P).mpr hv)
      rw [hq, map_zero]
    · apply top_unique
      intro v _
      refine Submodule.mem_sup.mpr ⟨v - s (P.mkQ v), ?_, _, ⟨P.mkQ v, rfl⟩, sub_add_cancel _ _⟩
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hs, sub_self]
  let b' := b.map e
  let := Fintype.ofFinite ((linearIndepOn_empty k id).extend (Set.empty_subset S))
  let a := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b').symm
  refine ⟨s.range, hcompl, b'.reindex a, m ∘ a.symm, fun i => ?_⟩
  simp only [Basis.reindex_apply, b', Basis.map_apply]
  change H (s (b (a.symm i))) = (-(m (a.symm i) : k)) • s (b (a.symm i))
  rw [show s (b (a.symm i)) = x (a.symm i) from b.constr_basis _ _ _]
  exact (hmx _).1

end Sl2Weights

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The nonpositive eigenbasis gives stability of the slice, and the
weight-two space lies in the opposite summand. -/
theorem normalSlice : NormalSliceStatement.{u,v} := by
  intro k _ _ _ _ _ L _ _ _ _ _ h z f t
  let E := ad k L z
  let B := ad k L f
  let H := ad k L h
  have hEB : E * B = B * E + H := by
    apply eq_add_of_sub_eq'
    rw [← Ring.lie_def, ← LieHom.map_lie, t.lie_e_f]
  have hHE : H * E = E * H + (2 : k) • E := by
    apply eq_add_of_sub_eq'
    rw [← Ring.lie_def, ← LieHom.map_lie, t.lie_h_e_smul k, map_smul]
  have hHB : H * B = B * H - (2 : k) • B := by
    rw [sub_eq_add_neg]
    apply eq_add_of_sub_eq'
    rw [← Ring.lie_def, ← LieHom.map_lie, t.lie_lie_smul_f k, map_neg, map_smul]
  obtain ⟨W, hW, b, m, hm⟩ := Sl2Weights.normal_basis hEB hHE hHB
  refine ⟨W, hW, ⟨b, m, hm⟩, rankJump t W hW ?_ ?_⟩
  · intro w hw
    have hb : (∑ i, b.repr ⟨w, hw⟩ i • (b i : L)) = w := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg W.subtype (b.sum_repr ⟨w, hw⟩)
    change H w ∈ W
    rw [← hb, map_sum]
    apply W.sum_mem
    intro i _
    rw [map_smul, hm]
    exact W.smul_mem _ (W.smul_mem _ (b i).property)
  · intro w hw hw2
    have hwE : w ∈ E.range := Sl2Weights.positive_mem_range hEB hHE (m := 2) (by decide)
      (by rw [Int.cast_ofNat]; exact hw2)
    exact Submodule.disjoint_def.mp hW.disjoint w hwE hw

end Langlands.Endoscopy.LieTrace
