import Langlands.Algebra.EnvelopingPBWSymbol
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Evaluation of PBW symbols with vector coefficients -/

open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

open Langlands.Archimedean.Kostant

variable {k L V : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup V] [Module k V] {r : ℕ} (b : Module.Basis (Fin r) k L)

local notation "U" => UniversalEnvelopingAlgebra k L
local notation "F" => degreeFiltration k L

/-- Evaluate the degree `d` PBW symbol at a linear functional on the Lie algebra. -/
def pbwEvaluation (d : ℕ) (f : L →ₗ[k] k) : U →ₗ[k] k :=
  (MvPolynomial.aeval (fun i => f (b i))).toLinearMap ∘ₗ pbwSymbol b d

theorem pbwEvaluation_word (d : ℕ) (f : L →ₗ[k] k) (l : List L)
    (hl : l.length ≤ d) :
    pbwEvaluation b d f (word k L l) =
      if l.length = d then (l.map f).prod else 0 := by
  have hlinear : (MvPolynomial.aeval (fun i => f (b i))).toLinearMap ∘ₗ
      pbwLinearPolynomial b = f := by
    apply b.ext
    intro i
    simp
  by_cases he : l.length = d
  · subst d
    rw [ite_eq_left rfl, pbwEvaluation, LinearMap.comp_apply, pbwSymbol_word]
    rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
    exact congrArg (fun g : L →ₗ[k] k => (l.map g).prod) hlinear
  · rw [ite_eq_right he, pbwEvaluation, LinearMap.comp_apply,
      pbwSymbol_eq_zero_of_lt b (lt_of_le_of_ne hl he) (word_mem_degreeFiltration k L l),
      map_zero]

private theorem mem_degreeFiltration_iff_repr {d : ℕ} {a : U} :
    a ∈ F d ↔ ∀ m : Fin r →₀ ℕ, d < m.degree → (pbwMonomialBasis b).repr a m = 0 := by
  constructor
  · intro ha m hm
    have h := congrArg (fun p : MvPolynomial (Fin r) k => p.coeff m)
      (pbwSymbol_eq_zero_of_lt b hm ha)
    simpa [pbwSymbol_coeff] using h
  · intro ha
    let B := pbwMonomialBasis b
    rw [← B.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    have hle : m.degree ≤ d := by
      by_contra! h
      exact (Finsupp.mem_support_iff.mp hm) (ha m h)
    rw [pbwMonomialBasis_apply]
    exact degreeFiltration_mono k L hle (orderedMonomial_mem_degreeFiltration k L b
      (bs := List.ofFn (id : Fin r → Fin r))
      (List.nodup_ofFn.mpr Function.injective_id)
      (fun i => List.mem_ofFn.mpr ⟨i, rfl⟩) m)

/-- A tensor with arbitrary vector coefficients has PBW degree at most `d` if it is
a linear combination of pure tensors whose enveloping factor has degree at most `d`. -/
def tensorDegreeFiltration (k L V : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup V] [Module k V] (d : ℕ) :
    Submodule k (UniversalEnvelopingAlgebra k L ⊗[k] V) :=
  Submodule.span k {z | ∃ (a : UniversalEnvelopingAlgebra k L) (v : V),
    a ∈ degreeFiltration k L d ∧ z = a ⊗ₜ[k] v}

theorem tmul_mem_tensorDegreeFiltration {d : ℕ} {a : U} (ha : a ∈ F d) (v : V) :
    a ⊗ₜ[k] v ∈ tensorDegreeFiltration k L V d :=
  Submodule.subset_span ⟨a, v, ha, rfl⟩

theorem tensorDegreeFiltration_mono : Monotone (tensorDegreeFiltration k L V) :=
  fun _ _ h => Submodule.span_mono fun _ ⟨a, v, ha, he⟩ =>
    ⟨a, v, degreeFiltration_mono k L h ha, he⟩

theorem exists_mem_tensorDegreeFiltration (z : U ⊗[k] V) :
    ∃ d, z ∈ tensorDegreeFiltration k L V d := by
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    obtain ⟨d, ha⟩ := exists_mem_degreeFiltration k L a
    exact ⟨d, tmul_mem_tensorDegreeFiltration ha v⟩
  | add z z' hz hz' =>
    obtain ⟨d, hd⟩ := hz
    obtain ⟨e, he⟩ := hz'
    exact ⟨max d e, Submodule.add_mem _ (tensorDegreeFiltration_mono (le_max_left _ _) hd)
      (tensorDegreeFiltration_mono (le_max_right _ _) he)⟩

private theorem mem_tensorDegreeFiltration_iff {ι : Type*} [DecidableEq ι] (c : Module.Basis ι k V)
    {d : ℕ} {z : U ⊗[k] V} :
    z ∈ tensorDegreeFiltration k L V d ↔
      ∀ i, TensorProduct.equivFinsuppOfBasisRight c z i ∈ F d := by
  classical
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, v, ha, rfl⟩ := hz
      intro i
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
      exact Submodule.smul_mem _ _ ha
    | zero => simp
    | add z z' _ _ hz hz' =>
      intro i
      rw [map_add, Finsupp.add_apply]
      exact Submodule.add_mem _ (hz i) (hz' i)
    | smul t z _ hz =>
      intro i
      rw [map_smul, Finsupp.smul_apply]
      exact Submodule.smul_mem _ _ (hz i)
  · intro hz
    let e := TensorProduct.equivFinsuppOfBasisRight (M := U) c
    rw [← e.symm_apply_apply z, TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum]
    exact Submodule.sum_mem _ fun i _ => tmul_mem_tensorDegreeFiltration (hz i) (c i)

/-- Evaluate the degree `d` symbol in the enveloping factor of a tensor. -/
def pbwTensorEvaluation (d : ℕ) (f : L →ₗ[k] k) : U ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ (pbwEvaluation b d f).rTensor V

@[simp] theorem pbwTensorEvaluation_tmul (d : ℕ) (f : L →ₗ[k] k) (a : U) (v : V) :
    pbwTensorEvaluation b d f (a ⊗ₜ[k] v) = pbwEvaluation b d f a • v := by
  simp [pbwTensorEvaluation]

private theorem coord_pbwTensorEvaluation {ι : Type*} [DecidableEq ι] (c : Module.Basis ι k V)
    (i : ι) (d : ℕ) (f : L →ₗ[k] k) (z : U ⊗[k] V) :
    c.coord i (pbwTensorEvaluation b d f z) =
      pbwEvaluation b d f (TensorProduct.equivFinsuppOfBasisRight c z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul a v => simp [Module.Basis.coord_apply, mul_comm]
  | add z z' hz hz' => rw [map_add, map_add, map_add, Finsupp.add_apply, map_add, hz, hz']

section Complex

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {r : ℕ} (b : Module.Basis (Fin r) ℂ L)

private theorem pbwSymbol_eq_zero_of_evaluation (d : ℕ) {a : UniversalEnvelopingAlgebra ℂ L}
    (h : ∀ t : Fin r → ℝ, pbwEvaluation b d (b.constr ℂ fun i => (t i : ℂ)) a = 0) :
    pbwSymbol b d a = 0 := by
  refine MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) fun x hx => ?_
  choose t ht using fun i => hx i (Set.mem_univ i)
  obtain rfl : x = fun i => (t i : ℂ) := funext fun i => (ht i).symm
  simpa [pbwEvaluation, MvPolynomial.aeval_def, MvPolynomial.eval₂_id] using h t

/-- Vanishing of the top evaluations on all real coordinate tuples forces the PBW
coefficients of the specified degree to vanish. -/
private theorem pbwTensorCoefficients_eq_zero_of_evaluation {ι : Type*} [DecidableEq ι]
    (c : Module.Basis ι ℂ V)
    (d : ℕ) {z : UniversalEnvelopingAlgebra ℂ L ⊗[ℂ] V}
    (h : ∀ t : Fin r → ℝ, pbwTensorEvaluation b d (b.constr ℂ fun i => (t i : ℂ)) z = 0)
    (i : ι) (m : Fin r →₀ ℕ) (hm : m.degree = d) :
    (pbwMonomialBasis b).repr (TensorProduct.equivFinsuppOfBasisRight c z i) m = 0 := by
  have hs : pbwSymbol b d (TensorProduct.equivFinsuppOfBasisRight c z i) = 0 :=
    pbwSymbol_eq_zero_of_evaluation b d fun t => by
      rw [← coord_pbwTensorEvaluation b c i, h t, map_zero]
  have he := congrArg (fun p : MvPolynomial (Fin r) ℂ => p.coeff m) hs
  simpa [pbwSymbol_coeff, hm] using he

theorem mem_tensorDegreeFiltration_of_evaluation {d : ℕ}
    {z : UniversalEnvelopingAlgebra ℂ L ⊗[ℂ] V} (hz : z ∈ tensorDegreeFiltration ℂ L V (d + 1))
    (h : ∀ t : Fin r → ℝ,
      pbwTensorEvaluation b (d + 1) (b.constr ℂ fun i => (t i : ℂ)) z = 0) :
    z ∈ tensorDegreeFiltration ℂ L V d := by
  classical
  let c := Module.Free.chooseBasis ℂ V
  have hz' := (mem_tensorDegreeFiltration_iff c).mp hz
  refine (mem_tensorDegreeFiltration_iff c).mpr fun i => (mem_degreeFiltration_iff_repr b).mpr ?_
  intro m hm
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hm) with he | he
  · exact pbwTensorCoefficients_eq_zero_of_evaluation b c (d + 1) h i m he.symm
  · exact (mem_degreeFiltration_iff_repr b).mp (hz' i) m he

theorem eq_zero_of_mem_tensorDegreeFiltration_zero {z : UniversalEnvelopingAlgebra ℂ L ⊗[ℂ] V}
    (hz : z ∈ tensorDegreeFiltration ℂ L V 0)
    (h : ∀ t : Fin r → ℝ, pbwTensorEvaluation b 0 (b.constr ℂ fun i => (t i : ℂ)) z = 0) :
    z = 0 := by
  classical
  let c := Module.Free.chooseBasis ℂ V
  apply (TensorProduct.equivFinsuppOfBasisRight c).injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  apply (pbwMonomialBasis b).repr.injective
  ext m
  rw [map_zero, Finsupp.zero_apply]
  rcases Nat.eq_zero_or_pos m.degree with he | he
  · exact pbwTensorCoefficients_eq_zero_of_evaluation b c 0 h i m he
  · exact (mem_degreeFiltration_iff_repr b).mp ((mem_tensorDegreeFiltration_iff c).mp hz i) m he

end Complex

end Langlands.Algebra.UniversalEnveloping
