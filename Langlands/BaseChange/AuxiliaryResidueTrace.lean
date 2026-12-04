import Langlands.BaseChange.AuxiliaryTransferUnit
import Langlands.BushnellKutzko.CorestrictionLatticeDual
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Perfect

/-!
# Traces in an unramified extension

For an extension `E/F` of nonarchimedean local fields with an integral basis, in which a
uniformizer of `F` stays a uniformizer of `E` and the residue field of `E` has `q_F^d`
elements, the trace of an integral element is integral, the residues of the integral basis
form a basis of `k_E` over `k_F`, the trace reduces to the residual trace, and the trace maps
`O_E` onto `O_F`. Consequently, for an additive character `ψ` of `F` trivial on `ϖ O_F` and
nontrivial on `O_F`, the character `ψ ∘ Tr_{E/F}` of `E` is trivial on `ϖ O_E` and
nontrivial on `O_E`. In Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.1
(printed pp. 185–186), this additive character of `E` forms the inducing character on the
principal congruence subgroup `K_a(E)` of `GL_m(E)`. The module also
records `tr(ι(A)) = Tr_{E/F}(tr A)` for the restriction of scalars `ι`.
-/

noncomputable section

open ValuativeRel Langlands.BushnellKutzko

namespace Langlands.BaseChange.AuxiliaryTransfer

open Langlands.BaseChange.ResidueRigidity

universe u v

section Trace

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E)

/-- `tr(ι(A)) = Tr_{E/F}(tr A)`. -/
theorem trace_restrictionMatrixAlgHom {m : ℕ} (A : Matrix (Fin m) (Fin m) E) :
    (restrictionMatrixAlgHom b m A).trace = Algebra.trace F E A.trace := by
  rw [Matrix.trace, Matrix.trace, map_sum]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, restrictionMatrixAlgHom_apply,
    Equiv.symm_apply_apply]
  rfl

end Trace

end Langlands.BaseChange.AuxiliaryTransfer

namespace Langlands.BaseChange.ResidueRigidity

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] {d : ℕ} {b : Module.Basis (Fin d) F E}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
theorem IsIntegralBasis.trace_mem (hb : IsIntegralBasis b) {x : E} (hx : x ∈ 𝒪[E]) :
    Algebra.trace F E x ∈ 𝒪[F] := by
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
  exact Subring.sum_mem _ fun i _ => (hb.leftMulMatrix_mem_iff x).2 hx i i

/-- The trace as a map `O_E → O_F`. -/
def IsIntegralBasis.integerTrace (hb : IsIntegralBasis b) : 𝒪[E] →+ 𝒪[F] where
  toFun x := ⟨Algebra.trace F E x, hb.trace_mem x.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
theorem IsIntegralBasis.integerTrace_coe (hb : IsIntegralBasis b) (x : 𝒪[E]) :
    (hb.integerTrace x : F) = Algebra.trace F E x :=
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
theorem IsIntegralBasis.integerTrace_mul (hb : IsIntegralBasis b) (a : 𝒪[F]) (x : 𝒪[E]) :
    hb.integerTrace (hb.integerMap a * x) = a * hb.integerTrace x := by
  apply Subtype.ext
  change Algebra.trace F E (algebraMap F E a * x) = a * Algebra.trace F E x
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

section Residue

variable (hb : IsIntegralBasis b)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
/-- An integral element is the combination of the basis with its integral coordinates. -/
theorem IsIntegralBasis.eq_sum (x : 𝒪[E]) :
    x = ∑ i, hb.integerMap ⟨b.repr x i, (hb.mem_iff x).1 x.2 i⟩ * ⟨b i, hb.basis_mem i⟩ := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  conv_lhs => rw [← b.sum_repr (x : E)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]
  rfl

include hb in
/-- **Residual trace.** If the residue field of `E` has `q_F^d` elements, there is an integral
element whose trace is a unit. -/
theorem IsIntegralBasis.exists_isUnit_integerTrace
    [Fintype (IsLocalRing.ResidueField 𝒪[E])] [Fintype (IsLocalRing.ResidueField 𝒪[F])]
    (hcard : Fintype.card (IsLocalRing.ResidueField 𝒪[E]) =
      Fintype.card (IsLocalRing.ResidueField 𝒪[F]) ^ d) :
    ∃ c : 𝒪[E], IsUnit (hb.integerTrace c) := by
  classical
  let := hb.isLocalHom_integerMap
  set ρ := IsLocalRing.ResidueField.map hb.integerMap
  let alg : Algebra (IsLocalRing.ResidueField 𝒪[F]) (IsLocalRing.ResidueField 𝒪[E]) :=
    ρ.toAlgebra
  set rE := IsLocalRing.residue 𝒪[E]
  set rF := IsLocalRing.residue 𝒪[F]
  set bbar : Fin d → IsLocalRing.ResidueField 𝒪[E] := fun i => rE ⟨b i, hb.basis_mem i⟩
  have hres : ∀ x : 𝒪[E], rE x = ∑ i, rF ⟨b.repr x i, (hb.mem_iff x).1 x.2 i⟩ • bbar i := by
    intro x
    conv_lhs => rw [hb.eq_sum x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Algebra.smul_def]
    rfl
  have hspan : ⊤ ≤ Submodule.span (IsLocalRing.ResidueField 𝒪[F]) (Set.range bbar) := by
    intro y _
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    rw [hres x]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hq : 2 ≤ Fintype.card (IsLocalRing.ResidueField 𝒪[F]) := Fintype.one_lt_card
  have hfin : Module.finrank (IsLocalRing.ResidueField 𝒪[F]) (IsLocalRing.ResidueField 𝒪[E]) =
      d := by
    have h1 := Module.card_eq_pow_finrank (K := IsLocalRing.ResidueField 𝒪[F])
      (V := IsLocalRing.ResidueField 𝒪[E])
    rw [hcard] at h1
    exact (Nat.pow_right_injective hq h1).symm
  set B := basisOfTopLeSpanOfCardEqFinrank bbar hspan (by rw [Fintype.card_fin, hfin])
  have hB : ∀ i, B i = bbar i := fun i => by
    rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  have hrepr : ∀ (x : 𝒪[E]) (i : Fin d),
      B.repr (rE x) i = rF ⟨b.repr x i, (hb.mem_iff x).1 x.2 i⟩ := by
    intro x i
    rw [hres x]
    simp_rw [← hB]
    rw [B.repr_sum_self]
  have htr : ∀ c : 𝒪[E], Algebra.trace (IsLocalRing.ResidueField 𝒪[F])
      (IsLocalRing.ResidueField 𝒪[E]) (rE c) = rF (hb.integerTrace c) := by
    intro c
    rw [Algebra.trace_eq_matrix_trace B, Matrix.trace]
    have h2 : hb.integerTrace c = ∑ i, ⟨Algebra.leftMulMatrix b (c : E) i i,
        (hb.leftMulMatrix_mem_iff c).2 c.2 i i⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, IsIntegralBasis.integerTrace_coe, Algebra.trace_eq_matrix_trace b,
        Matrix.trace]
      rfl
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hB]
    have h3 : rE c * bbar i = rE (c * ⟨b i, hb.basis_mem i⟩) := (map_mul _ _ _).symm
    rw [h3, hrepr]
    congr 2
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    rfl
  obtain ⟨y, hy⟩ := Algebra.trace_surjective (IsLocalRing.ResidueField 𝒪[F])
    (IsLocalRing.ResidueField 𝒪[E]) 1
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective y
  refine ⟨c, AuxiliaryTransfer.isUnit_of_residue_ne_zero ?_⟩
  rw [← htr, hy]
  exact one_ne_zero

include hb in
/-- **The trace is onto.** -/
theorem IsIntegralBasis.exists_integerTrace_eq
    [Fintype (IsLocalRing.ResidueField 𝒪[E])] [Fintype (IsLocalRing.ResidueField 𝒪[F])]
    (hcard : Fintype.card (IsLocalRing.ResidueField 𝒪[E]) =
      Fintype.card (IsLocalRing.ResidueField 𝒪[F]) ^ d) (c₀ : 𝒪[F]) :
    ∃ c : 𝒪[E], hb.integerTrace c = c₀ := by
  obtain ⟨c, hc⟩ := hb.exists_isUnit_integerTrace hcard
  refine ⟨hb.integerMap (c₀ * (hc.unit⁻¹ : 𝒪[F]ˣ)) * c, ?_⟩
  rw [hb.integerTrace_mul, mul_assoc, show ((hc.unit⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) * hb.integerTrace c = 1
    from hc.val_inv_mul, mul_one]

end Residue

/-- The additive character `ψ ∘ Tr_{E/F}` of `E`. -/
def traceAddChar (ψ : AddChar F Circle) : AddChar E Circle :=
  ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem traceAddChar_apply (ψ : AddChar F Circle) (x : E) :
    traceAddChar ψ x = ψ (Algebra.trace F E x) :=
  rfl

/-- `ψ ∘ Tr` is trivial on `ϖ O_E` when `ψ` is trivial on `ϖ O_F` and `ϖ` is a uniformizer of
both fields. -/
theorem IsIntegralBasis.traceAddChar_eq_one (hb : IsIntegralBasis b) {ϖ : 𝒪[F]}
    (hϖ : Irreducible ϖ) {ϖ' : 𝒪[E]} (hϖ' : Irreducible ϖ')
    (hϖϖ : (ϖ' : E) = algebraMap F E ϖ) (ψ : AddChar F Circle)
    (hψ : ∀ t ∈ maximalIdealInField 𝒪[F] F, ψ t = 1) :
    ∀ t ∈ maximalIdealInField 𝒪[E] E, traceAddChar ψ t = 1 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [hϖ'.maximalIdeal_eq, SetLike.mem_coe, Ideal.mem_span_singleton'] at hx
  obtain ⟨s, rfl⟩ := hx
  rw [traceAddChar_apply]
  apply hψ
  refine ⟨ϖ * hb.integerTrace s, ?_, ?_⟩
  · rw [SetLike.mem_coe, hϖ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩
  · change (ϖ : F) * Algebra.trace F E (s : E) = Algebra.trace F E ((s : E) * ϖ')
    rw [hϖϖ, mul_comm (s : E), ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- `ψ ∘ Tr` is nontrivial on `O_E` when `ψ` is nontrivial on `O_F`. -/
theorem IsIntegralBasis.exists_traceAddChar_ne_one (hb : IsIntegralBasis b)
    [Fintype (IsLocalRing.ResidueField 𝒪[E])] [Fintype (IsLocalRing.ResidueField 𝒪[F])]
    (hcard : Fintype.card (IsLocalRing.ResidueField 𝒪[E]) =
      Fintype.card (IsLocalRing.ResidueField 𝒪[F]) ^ d)
    (ψ : AddChar F Circle) (hψO : ∃ c : 𝒪[F], ψ c ≠ 1) :
    ∃ c : 𝒪[E], traceAddChar ψ (c : E) ≠ 1 := by
  obtain ⟨c₀, hc₀⟩ := hψO
  obtain ⟨c, hc⟩ := hb.exists_integerTrace_eq hcard c₀
  refine ⟨c, ?_⟩
  rw [traceAddChar_apply, ← hb.integerTrace_coe, hc]
  exact hc₀

end Langlands.BaseChange.ResidueRigidity
