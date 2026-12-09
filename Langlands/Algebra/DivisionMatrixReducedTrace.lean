import Langlands.Algebra.DivisionTraceDual

/-! # The reduced trace of an algebra isomorphic to `M_m(D)`

For a central simple algebra `B` over a nonarchimedean local field `K` with an isomorphism
`e : B ≃ M_m(D)`, `D` a central division algebra, the reduced trace of `x ∈ B` is the sum of the
reduced traces of the diagonal entries of `e x`.
-/

noncomputable section

open Matrix Module
open scoped TensorProduct

namespace Langlands.CentralDivision

universe u

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]
  {B : Type u} [Ring B] [Algebra K B] [FiniteDimensional K B] [Algebra.IsCentral K B]
  [IsSimpleRing B] {m : ℕ}

variable (K D m) in
/-- Left multiplication on `D` in the right `K(ϖ)`-basis, applied entrywise to `M_m(D)` and
flattened: a `K`-algebra map `M_m(D) → M_{m × d}(K(ϖ))`. -/
def matrixLeftMulCoord :
    Matrix (Fin m) (Fin m) D →ₐ[K]
      Matrix (Fin m × Fin (CentralSimple.reducedDegree K D))
        (Fin m × Fin (CentralSimple.reducedDegree K D)) (uniformizerField K D) :=
  (Matrix.compAlgEquiv (Fin m) (Fin (CentralSimple.reducedDegree K D)) (uniformizerField K D)
    K).toAlgHom.comp (leftMulCoord K D).mapMatrix

theorem matrixLeftMulCoord_apply (X : Matrix (Fin m) (Fin m) D)
    (a b : Fin m) (i j : Fin (CentralSimple.reducedDegree K D)) :
    matrixLeftMulCoord K D m X (a, i) (b, j) = leftMulCoord K D (X a b) i j := rfl

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K B]
  [Algebra.IsCentral K B] [IsSimpleRing B] in
/-- `finrank K B = (m d)²` for `B ≃ M_m(D)`. -/
theorem finrank_eq_of_algEquiv (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    finrank K B = (m * CentralSimple.reducedDegree K D) * (m * CentralSimple.reducedDegree K D) := by
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
    CentralSimple.finrank_eq_reducedDegree_mul_self K D]
  ring

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The reduced degree of `B ≃ M_m(D)` is `m d`. -/
theorem reducedDegree_eq_of_algEquiv (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    CentralSimple.reducedDegree K B = m * CentralSimple.reducedDegree K D := by
  have h := CentralSimple.finrank_eq_reducedDegree_mul_self K B
  rw [finrank_eq_of_algEquiv e] at h
  exact (Nat.mul_self_inj.mp h).symm

/-- The algebra map `K(ϖ) ⊗_K B → M_{m × d}(K(ϖ))`, `c ⊗ x ↦ c · [e x]`. -/
def matrixTraceChartHom (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    uniformizerField K D ⊗[K] B →ₐ[uniformizerField K D]
      Matrix (Fin m × Fin (CentralSimple.reducedDegree K D))
        (Fin m × Fin (CentralSimple.reducedDegree K D)) (uniformizerField K D) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) ((matrixLeftMulCoord K D m).comp e.toAlgHom)
    (fun c x => by rw [Algebra.ofId_apply]; exact Algebra.commutes c _)

omit [FiniteDimensional K B] [Algebra.IsCentral K B] [IsSimpleRing B] in
theorem matrixTraceChartHom_one_tmul (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (x : B) :
    matrixTraceChartHom e (1 ⊗ₜ[K] x) = matrixLeftMulCoord K D m (e x) := by
  rw [matrixTraceChartHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

theorem matrixTraceChartHom_bijective (hm : 0 < m) (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    Function.Bijective (matrixTraceChartHom e) := by
  have : IsSimpleRing (uniformizerField K D ⊗[K] B) :=
    CentralSimple.isSimpleRing_baseChange K B (uniformizerField K D)
  have : Nonempty (Fin m × Fin (CentralSimple.reducedDegree K D)) :=
    ⟨(⟨0, hm⟩, ⟨0, CentralSimple.reducedDegree_pos K D⟩)⟩
  have hinj : Function.Injective (matrixTraceChartHom e) :=
    RingHom.injective (matrixTraceChartHom e).toRingHom
  refine ⟨hinj, ?_⟩
  have hdim : finrank (uniformizerField K D) (uniformizerField K D ⊗[K] B) =
      finrank (uniformizerField K D)
        (Matrix (Fin m × Fin (CentralSimple.reducedDegree K D))
          (Fin m × Fin (CentralSimple.reducedDegree K D)) (uniformizerField K D)) := by
    rw [Module.finrank_baseChange, finrank_eq_of_algEquiv e, Module.finrank_matrix]
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (matrixTraceChartHom e).toLinearMap)).mp hinj

/-- For `m > 0`, the splitting chart `K(ϖ) ⊗_K B ≃ M_n(K(ϖ))`, `n = m d`, built from `e`. -/
def matrixTraceChart (hm : 0 < m) (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    uniformizerField K D ⊗[K] B ≃ₐ[uniformizerField K D]
      Matrix (Fin (CentralSimple.reducedDegree K B)) (Fin (CentralSimple.reducedDegree K B))
        (uniformizerField K D) :=
  (AlgEquiv.ofBijective (matrixTraceChartHom e) (matrixTraceChartHom_bijective hm e)).trans
    (Matrix.reindexAlgEquiv (uniformizerField K D) (uniformizerField K D)
      (finProdFinEquiv.trans (finCongr (reducedDegree_eq_of_algEquiv e).symm)))

/-- **The reduced trace of `B ≃ M_m(D)`.** For `m > 0`, `Trd_B x = ∑_a Trd_D ((e x)_{a a})`. -/
theorem reducedTraceLinear_eq_sum_diag (hm : 0 < m) (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D)
    (x : B) :
    CentralSimple.reducedTraceLinear K B x =
      ∑ a, CentralSimple.reducedTraceLinear K D (e x a a) := by
  apply (algebraMap K (uniformizerField K D)).injective
  rw [CentralSimple.algebraMap_reducedTraceLinear K B (matrixTraceChart hm e), map_sum]
  simp_rw [CentralSimple.algebraMap_reducedTraceLinear K D (traceChart K D), traceChart_one_tmul]
  change (Matrix.reindex _ _ (matrixTraceChartHom e (1 ⊗ₜ[K] x))).trace = _
  rw [matrixTraceChartHom_one_tmul]
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp (finProdFinEquiv.trans (finCongr (reducedDegree_eq_of_algEquiv e).symm)).symm
    (fun p => matrixLeftMulCoord K D m (e x) p p), Fintype.sum_prod_type]
  rfl

/-- For `m > 0`, `Trd_B (x y) = ∑_{a, b} Trd_D ((e x)_{a b} (e y)_{b a})`. -/
theorem reducedTraceLinear_mul_eq_sum (hm : 0 < m) (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D)
    (x y : B) :
    CentralSimple.reducedTraceLinear K B (x * y) =
      ∑ a, ∑ b, CentralSimple.reducedTraceLinear K D (e x a b * e y b a) := by
  rw [reducedTraceLinear_eq_sum_diag hm e, map_mul]
  simp only [Matrix.mul_apply, map_sum]

/-- For `m > 0`, `Trd_B (e⁻¹(z E_{a b}) y) = Trd_D (z (e y)_{b a})`. -/
theorem reducedTraceLinear_symm_single_mul (hm : 0 < m) (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D)
    (a b : Fin m) (z : D) (y : B) :
    CentralSimple.reducedTraceLinear K B (e.symm (Matrix.single a b z) * y) =
      CentralSimple.reducedTraceLinear K D (z * e y b a) := by
  rw [reducedTraceLinear_eq_sum_diag hm e, map_mul, e.apply_symm_apply,
    Finset.sum_eq_single a]
  · rw [Matrix.single_mul_apply_same]
  · intro c _ hc
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hc, map_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **The dual of `M_m(𝒪_D)` under the reduced trace.** For `m > 0`, an element `y ∈ B` satisfies
`Trd_B(x y) ∈ 𝒪_K` for every `x` with `e x ∈ M_m(𝒪_D)` exactly when every entry of `e y` lies in
`𝔭_D^{1-d}`. -/
theorem forall_valuation_reducedTrace_mul_le_one_iff_matrix (hm : 0 < m)
    (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (y : B) :
    (∀ x : B, (∀ a b, e x a b ∈ lattice K D 0) →
        ValuativeRel.valuation K (CentralSimple.reducedTraceLinear K B (x * y)) ≤ 1) ↔
      ∀ a b, e y a b ∈ lattice K D (1 - CentralSimple.reducedDegree K D) := by
  constructor
  · intro h a b
    rw [← forall_valuation_reducedTrace_mul_le_one_iff]
    intro z hz
    have := h (e.symm (Matrix.single b a z)) (fun c c' => by
      rw [e.apply_symm_apply, Matrix.single_apply]
      split_ifs
      exacts [hz, zero_mem _])
    rwa [reducedTraceLinear_symm_single_mul hm e] at this
  · intro h x hx
    rw [reducedTraceLinear_mul_eq_sum hm e]
    exact Valuation.map_sum_le _ fun a _ => Valuation.map_sum_le _ fun b _ =>
      (forall_valuation_reducedTrace_mul_le_one_iff _).mpr (h b a) _ (hx a b)

end Langlands.CentralDivision
