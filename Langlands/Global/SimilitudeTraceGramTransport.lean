import Langlands.Global.FiniteAdelicGramDeterminant
import Langlands.Global.SimilitudeLieLatticeTransport
import Langlands.Shimura.Unitary.RationalTrace

/-! # Transport of similitude trace Gram determinants -/

noncomputable section

open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Global Langlands.Algebra

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Zf" => integralFiniteAdeles ℚ

/-- The matrix of the regular trace pairing on a finite rational family. -/
def traceGramMatrix {ι : Type*} (b : ι → B) : Matrix ι ι ℚ :=
  Matrix.of fun i j => regularTraceForm ℚ B (b i) (b j)

omit [Module.Finite ℚ B] in
private theorem baseChange_independent {ι : Type*} {b : ι → B}
    (hb : LinearIndependent ℚ b) : LinearIndependent Af (fun i => (1 : Af) ⊗ₜ[ℚ] b i) := by
  let W := Submodule.span ℚ (Set.range b)
  have h : Function.Injective (W.subtype.baseChange Af) :=
    Module.Flat.lTensor_preserves_injective_linearMap W.subtype Subtype.val_injective
  simpa only [Function.comp_def, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul,
    Submodule.subtype_apply, Module.Basis.coe_span_apply] using
    ((Module.Basis.span hb).baseChange Af).linearIndependent.map' (W.subtype.baseChange Af)
      (LinearMap.ker_eq_bot.mpr h)

omit [Module.Finite ℚ B] in
private theorem mem_adelicIntegralSpan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → B) (i : ι) : ((1 : Af) ⊗ₜ[ℚ] b i) ∈ RationalLattice.adelicIntegralSpan b := by
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · intro j _
    by_cases hj : j = i
    · simp [hj]
    · simp [Pi.single_eq_of_ne hj]
  · rw [Fintype.linearCombination_apply_single, one_smul]

private theorem regularTraceForm_transport (e : Bf ≃ₐ[Af] Bf) (x y : B) :
    regularTraceForm Af Bf (e ((1 : Af) ⊗ₜ[ℚ] x)) (e ((1 : Af) ⊗ₜ[ℚ] y)) =
      algebraMap ℚ Af (regularTraceForm ℚ B x y) := by
  have h (z : Bf) : LinearMap.mulLeft Af (e z) =
      e.toLinearEquiv.conj (LinearMap.mulLeft Af z) := by
    ext t
    simp [LinearEquiv.conj_apply]
  rw [regularTraceForm_apply, regularTraceForm_apply, ← _root_.map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, regularTrace_apply, h, LinearMap.trace_conj']
  exact regularTrace_one_tmul (S := Af) (x * y)

/-- If finite adelic transport identifies the completed integral spans of
two rationally independent families, their absolute trace Gram determinants agree. -/
theorem abs_traceGramDet_eq_of_adelicIntegralSpan_image {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : ι → B) (b' : κ → B) (hb : LinearIndependent ℚ b) (hb' : LinearIndependent ℚ b')
    (e : Bf ≃ₐ[Af] Bf)
    (he : e '' RationalLattice.adelicIntegralSpan b' = RationalLattice.adelicIntegralSpan b) :
    |traceGramDet b'| = |traceGramDet b| := by
  let x := fun i => (1 : Af) ⊗ₜ[ℚ] b i
  let x' := fun j => (1 : Af) ⊗ₜ[ℚ] b' j
  let L := Fintype.linearCombination Af x
  let L' := Fintype.linearCombination Af x'
  have hL : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp (baseChange_independent hb)
  have hL' : Function.Injective L' :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp (baseChange_independent hb')
  have hforward (j : κ) : ∃ c : ι → Af, (∀ i, c i ∈ Zf) ∧ L c = e (x' j) := by
    have hmem : e (x' j) ∈ RationalLattice.adelicIntegralSpan b := by
      rw [← he]
      exact ⟨_, mem_adelicIntegralSpan b' j, rfl⟩
    obtain ⟨c, hc, h⟩ := hmem
    exact ⟨c, fun i => hc i trivial, h⟩
  have hbackward (i : ι) : ∃ c : κ → Af, (∀ j, c j ∈ Zf) ∧ L' c = e.symm (x i) := by
    have hmem := mem_adelicIntegralSpan b i
    rw [← he] at hmem
    obtain ⟨_, ⟨c, hc, rfl⟩, h⟩ := hmem
    exact ⟨c, fun j => hc j trivial, by simpa only [e.symm_apply_apply] using congrArg e.symm h⟩
  choose u huZ hu using hforward
  choose v hvZ hv using hbackward
  let T := Fintype.linearCombination Af u
  let S := Fintype.linearCombination Af v
  have hT (c : κ → Af) : L (T c) = e (L' c) := by
    simp only [T, Fintype.linearCombination_apply, _root_.map_sum, map_smul, hu]
    simp only [L', Fintype.linearCombination_apply, _root_.map_sum, map_smul]
  have hS (c : ι → Af) : L' (S c) = e.symm (L c) := by
    simp only [S, Fintype.linearCombination_apply, _root_.map_sum, map_smul, hv]
    simp only [L, Fintype.linearCombination_apply, _root_.map_sum, map_smul]
  have hTS (c : ι → Af) : T (S c) = c := hL (by rw [hT, hS, e.apply_symm_apply])
  let changeCoords : (κ → Af) ≃ₗ[Af] (ι → Af) :=
    { T with
      invFun := S
      left_inv := fun c => hL' (by
        change L' (S (T c)) = L' c
        rw [hS, hT, e.symm_apply_apply])
      right_inv := hTS }
  let p : FinitePlace ℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
  let : Nontrivial Af := (RestrictedProduct.evalRingHom (FiniteCompletion ℚ) p).domain_nontrivial
  have hcard : Fintype.card κ = Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using changeCoords.finrank_eq
  let q : ι ≃ κ := Fintype.equivOfCardEq hcard.symm
  let U : Matrix ι ι Af := Matrix.of fun i j => u (q j) i
  let V : Matrix ι ι Af := Matrix.of fun i j => v j (q i)
  have hUV : U * V = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ k : ι, u (q k) i * v j (q k)) = if i = j then 1 else 0
    rw [Equiv.sum_comp q (fun k => u k i * v j k)]
    have h := congrFun (hTS (Pi.single j 1)) i
    simp only [S, T, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    simpa [Pi.single_apply, eq_comm, mul_comm] using h
  have htrace (i j : ι) :
      regularTraceForm Af Bf (L (u (q i))) (L (u (q j))) =
        ∑ k : ι, ∑ l : ι, u (q i) k *
          (algebraMap ℚ Af (regularTraceForm ℚ B (b k) (b l)) * u (q j) l) := by
    simp only [L, Fintype.linearCombination_apply]
    rw [LinearMap.map_sum₂]
    apply Finset.sum_congr rfl
    intro k _
    rw [LinearMap.map_smul₂, _root_.map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul]
    change u (q i) k *
      (u (q j) l * regularTraceForm Af Bf ((1 : Af) ⊗ₜ[ℚ] b k) ((1 : Af) ⊗ₜ[ℚ] b l)) = _
    have h := regularTraceForm_transport (AlgEquiv.refl : Bf ≃ₐ[Af] Bf) (b k) (b l)
    change regularTraceForm Af Bf ((1 : Af) ⊗ₜ[ℚ] b k) ((1 : Af) ⊗ₜ[ℚ] b l) = _ at h
    rw [h, mul_comm (u (q j) l)]
  have hG : (traceGramMatrix (b' ∘ q)).map (algebraMap ℚ Af) =
      U.transpose * (traceGramMatrix b).map (algebraMap ℚ Af) * U := by
    apply Matrix.ext
    intro i j
    change algebraMap ℚ Af (regularTraceForm ℚ B (b' (q i)) (b' (q j))) = _
    rw [← regularTraceForm_transport e]
    change regularTraceForm Af Bf (e (x' (q i))) (e (x' (q j))) = _
    rw [← hu (q i), ← hu (q j), htrace, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.map_apply,
      traceGramMatrix, Finset.mul_sum]
  have hdet := RationalLattice.abs_det_eq_of_integral_congruence
    (traceGramMatrix b) (traceGramMatrix (b' ∘ q)) U V
    (fun i j => huZ (q j) i) (fun i j => hvZ j (q i)) hUV hG
  change |(traceGramMatrix b').det| = |(traceGramMatrix b).det|
  rwa [show traceGramMatrix (b' ∘ q) = (traceGramMatrix b').submatrix q q from rfl,
    Matrix.det_submatrix_equiv_self] at hdet

omit [Algebra ℚ B] [Module.Finite ℚ B] in
private theorem span_congruenceLieLattice_basis (L : Submodule ℤ B) {ι : Type*}
    (b : Module.Basis ι ℤ L) : Submodule.span ℤ (Set.range fun i => (b i : B)) = L := by
  rw [show (Set.range fun i => (b i : B)) = L.subtype '' Set.range b by
    rw [← Set.range_comp]; rfl, ← Submodule.map_span, b.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- The absolute trace Gram determinants agree for the congruence Lie lattices
over an order and its finite adelic transport by an involution-intertwiner. -/
theorem abs_traceGramDet_eq_transportedOrder (σ σ' : AlgebraInvolution ℚ B) (e : Bf ≃ₐ[Af] Bf)
    (he : ∀ x, e (σ'.baseChange Af x) = σ.baseChange Af (e x))
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : 0 < N) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis ι ℤ (σ.congruenceLieLattice (transportedOrder e Λ) N))
    (b' : Module.Basis κ ℤ (σ'.congruenceLieLattice Λ N)) :
    |traceGramDet (fun j => (b' j : B))| = |traceGramDet (fun i => (b i : B))| := by
  refine abs_traceGramDet_eq_of_adelicIntegralSpan_image _ _ ?_ ?_ e ?_
  · rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
    exact b.linearIndependent.map' (σ.congruenceLieLattice (transportedOrder e Λ) N).subtype
      (Submodule.ker_subtype _)
  · rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
    exact b'.linearIndependent.map' (σ'.congruenceLieLattice Λ N).subtype (Submodule.ker_subtype _)
  · rw [← RationalLattice.closure_intSpan_diagonal, span_congruenceLieLattice_basis _ b',
      ← RationalLattice.closure_intSpan_diagonal, span_congruenceLieLattice_basis _ b]
    exact congruenceLieLattice_closure_image_transportedOrder σ σ' e he Λ hfg hspan hN

end Langlands.Shimura.AlgebraInvolution
