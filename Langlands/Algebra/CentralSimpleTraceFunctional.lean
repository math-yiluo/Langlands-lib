import Langlands.Algebra.CentralSimpleReducedTrace
import Mathlib.RingTheory.Trace.Basic

/-! # Trace-like functionals on central simple algebras

Let `g` be a linear functional that vanishes on commutators. On `M_n(Λ)` it is a multiple of the
trace, in every characteristic. On a central simple `K`-algebra of reduced degree `deg` it
satisfies `deg · g = g(1) · Trd`. When `K` has characteristic zero, `deg` is invertible, and an
`F`-valued functional, with `K / F` finite separable, is `x ↦ Tr_{K/F}(c · Trd x)` for a constant
`c ∈ K` read off from its restriction to `K`. Without characteristic zero the values on the
centre need not determine `g`: on `M_2(𝔽_2)` the zero functional and the trace agree on scalars. -/

noncomputable section

open scoped TensorProduct

set_option linter.unusedSectionVars false

namespace Langlands.CentralSimple

universe u

/-- A linear functional on `M_n(Λ)` with `g (X Y) = g (Y X)` is a multiple of the trace. -/
theorem exists_eq_mul_trace_of_map_mul_comm {Λ : Type*} [Field Λ] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) Λ →ₗ[Λ] Λ) (hg : ∀ X Y, g (X * Y) = g (Y * X)) :
    ∃ c : Λ, ∀ X, g X = c * X.trace := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun X => ?_⟩
    have : X = 0 := Subsingleton.elim _ _
    simp [this]
  have hoff : ∀ i j : Fin n, i ≠ j → ∀ a : Λ, g (Matrix.single i j a) = 0 := by
    intro i j hij a
    have h1 : Matrix.single i j a = Matrix.single i i 1 * Matrix.single i j a := by
      rw [Matrix.single_mul_single_same, one_mul]
    rw [h1, hg, Matrix.single_mul_single_of_ne (h := hij.symm), map_zero]
  have hdiag : ∀ i j : Fin n, g (Matrix.single i i 1) = g (Matrix.single j j 1) := by
    intro i j
    have h1 : Matrix.single i i (1 : Λ) = Matrix.single i j 1 * Matrix.single j i 1 := by
      rw [Matrix.single_mul_single_same, one_mul]
    have h2 : Matrix.single j j (1 : Λ) = Matrix.single j i 1 * Matrix.single i j 1 := by
      rw [Matrix.single_mul_single_same, one_mul]
    rw [h1, hg, ← h2]
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨g (Matrix.single i0 i0 1), fun X => ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  rw [map_sum, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single i (fun j _ hj => hoff i j (Ne.symm hj) _) (by simp)]
  have : Matrix.single i i (X i i) = X i i • Matrix.single i i (1 : Λ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, hdiag i i0, Matrix.diag_apply, mul_comm]

section CentralSimple

variable (K B : Type u) [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B]
  [Algebra.IsCentral K B] [IsSimpleRing B]

/-- The base change of a `K`-linear functional on `B`, as a `Λ`-linear functional on `Λ ⊗ B`. -/
private def baseChangeFunctional (Λ : Type u) [Field Λ] [Algebra K Λ] (g : B →ₗ[K] K) :
    Λ ⊗[K] B →ₗ[Λ] Λ :=
  (TensorProduct.AlgebraTensorModule.rid K Λ Λ).toLinearMap ∘ₗ g.baseChange Λ

private theorem baseChangeFunctional_tmul (Λ : Type u) [Field Λ] [Algebra K Λ] (g : B →ₗ[K] K)
    (t : Λ) (b : B) : baseChangeFunctional K B Λ g (t ⊗ₜ[K] b) = g b • t := by
  simp [baseChangeFunctional]

private theorem baseChangeFunctional_mul_comm (Λ : Type u) [Field Λ] [Algebra K Λ]
    (g : B →ₗ[K] K) (hg : ∀ a b, g (a * b) = g (b * a)) (x y : Λ ⊗[K] B) :
    baseChangeFunctional K B Λ g (x * y) = baseChangeFunctional K B Λ g (y * x) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [add_mul, mul_add, map_add, map_add, hx, hx']
  | tmul s a =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [add_mul, mul_add, map_add, map_add, hy, hy']
    | tmul t b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        baseChangeFunctional_tmul, baseChangeFunctional_tmul, hg, mul_comm s t]

/-- A `K`-linear functional on a central simple algebra with `g (a b) = g (b a)` satisfies
`deg · g = g(1) · Trd`, where `deg` is the reduced degree. -/
theorem reducedDegree_mul_eq_mul_reducedTrace (g : B →ₗ[K] K)
    (hg : ∀ a b, g (a * b) = g (b * a)) (x : B) :
    (reducedDegree K B : K) * g x = g 1 * reducedTraceLinear K B x := by
  let Λ := finiteGaloisSplittingField K B
  let e := finiteGaloisSplittingChart K B
  let G : Matrix (Fin (reducedDegree K B)) (Fin (reducedDegree K B)) Λ →ₗ[Λ] Λ :=
    baseChangeFunctional K B Λ g ∘ₗ e.symm.toLinearEquiv.toLinearMap
  have hG : ∀ X Y, G (X * Y) = G (Y * X) := by
    intro X Y
    change baseChangeFunctional K B Λ g (e.symm (X * Y)) =
      baseChangeFunctional K B Λ g (e.symm (Y * X))
    rw [show e.symm (X * Y) = e.symm X * e.symm Y from map_mul e.symm X Y,
      show e.symm (Y * X) = e.symm Y * e.symm X from map_mul e.symm Y X,
      baseChangeFunctional_mul_comm K B Λ g hg]
  obtain ⟨c, hc⟩ := exists_eq_mul_trace_of_map_mul_comm G hG
  have hGx : ∀ b : B, G (e (1 ⊗ₜ[K] b)) = algebraMap K Λ (g b) := by
    intro b
    change baseChangeFunctional K B Λ g (e.symm (e (1 ⊗ₜ[K] b))) = _
    rw [AlgEquiv.symm_apply_apply, baseChangeFunctional_tmul, Algebra.smul_def, mul_one]
  have hx := hc (e (1 ⊗ₜ[K] x))
  have h1 := hc 1
  rw [hGx, ← algebraMap_reducedTraceLinear K B e x] at hx
  have he1 : e (1 ⊗ₜ[K] (1 : B)) = 1 := by
    rw [← Algebra.TensorProduct.one_def]
    exact map_one e
  rw [← he1, hGx, he1, Matrix.trace_one, Fintype.card_fin] at h1
  apply (algebraMap K Λ).injective
  rw [map_mul, map_mul, map_natCast, hx, h1]
  ring

end CentralSimple

section TraceDescent

variable (F K B : Type u) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
  [Algebra.IsSeparable F K] [Ring B] [Algebra K B] [Algebra F B] [IsScalarTower F K B]
  [FiniteDimensional K B] [Algebra.IsCentral K B] [IsSimpleRing B]

/-- The trace duality `K ≃ Hom_F(K, F)`, `c ↦ (k ↦ Tr_{K/F}(c k))`. -/
def traceDualEquiv : K ≃ₗ[F] Module.Dual F K :=
  (Algebra.traceForm F K).toDual (traceForm_nondegenerate F K)

theorem traceDualEquiv_apply (c k : K) :
    traceDualEquiv F K c k = Algebra.trace F K (c * k) := rfl

/-- `deg⁻¹` times the trace dual of the restriction of `f` to `K`, where `deg⁻¹` is the field
inverse (so `0` when `deg` vanishes in `K`). When `K` has characteristic zero and `f` vanishes on
commutators, this is the constant `c ∈ K` with `f = Tr_{K/F}(c · Trd)`
(`eq_trace_mul_reducedTrace`). -/
def traceFunctionalConstant (f : B →ₗ[F] F) : K :=
  (reducedDegree K B : K)⁻¹ *
    (traceDualEquiv F K).symm (f ∘ₗ (Algebra.linearMap K B).restrictScalars F)

/-- The functional `x ↦ (k ↦ f (k • x))`, transported to `K` by trace duality. -/
private def traceDualFunctional (f : B →ₗ[F] F) : B →ₗ[K] K where
  toFun x := (traceDualEquiv F K).symm (f ∘ₗ (LinearMap.toSpanSingleton K B x).restrictScalars F)
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext k
    simp [smul_add]
  map_smul' s x := by
    apply (traceDualEquiv F K).injective
    ext k
    rw [LinearEquiv.apply_symm_apply, RingHom.id_apply, smul_eq_mul, traceDualEquiv_apply,
      mul_comm s, mul_assoc, ← traceDualEquiv_apply, LinearEquiv.apply_symm_apply]
    simp [smul_smul, mul_comm]

private theorem traceDualEquiv_traceDualFunctional (f : B →ₗ[F] F) (x : B) (k : K) :
    traceDualEquiv F K (traceDualFunctional F K B f x) k = f (k • x) := by
  simp [traceDualFunctional]

/-- **Trace descent.** An `F`-linear functional `f` on a central simple `K`-algebra `B`, with
`K / F` finite separable and `K` of characteristic zero, that vanishes on commutators is
`x ↦ Tr_{K/F}(c · Trd x)` for `c = traceFunctionalConstant F K B f`. -/
theorem eq_trace_mul_reducedTrace [CharZero K] (f : B →ₗ[F] F)
    (hf : ∀ a b, f (a * b) = f (b * a)) (x : B) :
    f x = Algebra.trace F K (traceFunctionalConstant F K B f * reducedTraceLinear K B x) := by
  let g := traceDualFunctional F K B f
  have hg : ∀ a b, g (a * b) = g (b * a) := by
    intro a b
    apply (traceDualEquiv F K).injective
    ext k
    rw [traceDualEquiv_traceDualFunctional, traceDualEquiv_traceDualFunctional,
      ← smul_mul_assoc, hf, mul_smul_comm]
  have h := reducedDegree_mul_eq_mul_reducedTrace K B g hg x
  have hd : (reducedDegree K B : K) ≠ 0 := by
    have : 0 < reducedDegree K B := reducedDegree_pos K B
    exact_mod_cast this.ne'
  have hgx : g x = (reducedDegree K B : K)⁻¹ * g 1 * reducedTraceLinear K B x := by
    rw [mul_assoc, ← h, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  have hg1 : g 1 = (traceDualEquiv F K).symm (f ∘ₗ (Algebra.linearMap K B).restrictScalars F) := by
    apply (traceDualEquiv F K).injective
    ext k
    rw [traceDualEquiv_traceDualFunctional, LinearEquiv.apply_symm_apply]
    simp [Algebra.smul_def]
  calc f x = f ((1 : K) • x) := by rw [one_smul]
    _ = traceDualEquiv F K (g x) 1 := (traceDualEquiv_traceDualFunctional F K B f x 1).symm
    _ = _ := by
      rw [traceDualEquiv_apply, mul_one, hgx, hg1, traceFunctionalConstant, mul_assoc]

/-- The constant depends only on the restriction of the functional to `K` and on the reduced
degree. -/
theorem traceFunctionalConstant_congr {B' : Type u} [Ring B'] [Algebra K B'] [Algebra F B']
    [IsScalarTower F K B'] [FiniteDimensional K B'] [Algebra.IsCentral K B'] [IsSimpleRing B']
    (f : B →ₗ[F] F) (f' : B' →ₗ[F] F) (hdeg : reducedDegree K B = reducedDegree K B')
    (hK : ∀ k : K, f (algebraMap K B k) = f' (algebraMap K B' k)) :
    traceFunctionalConstant F K B f = traceFunctionalConstant F K B' f' := by
  rw [traceFunctionalConstant, traceFunctionalConstant, hdeg]
  congr 2
  ext k
  exact hK k

end TraceDescent

end Langlands.CentralSimple
