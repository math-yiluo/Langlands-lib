import Langlands.Representation.RealReductive.CasimirElement
import Langlands.Representation.RealReductive.InfinitesimalFactorialBound
import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-! # Central elements from traces of powers of the regular representation -/

set_option autoImplicit false

namespace Langlands.RealReductive

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

section Matrix

variable {E : Type*} [Ring E] [Algebra ℂ E] {d N : ℕ}

/-- The matrix `Ω(e) = ∑ₐ sₐ e(a) M(a)` with entries in a complex algebra `E`, for a family `e`
in `E`, real matrices `M(a)` and real signs `s(a)`. -/
noncomputable def traceMatrix (M : Fin N → Matrix (Fin d) (Fin d) ℝ) (s : Fin N → ℝ)
    (e : Fin N → E) : Matrix (Fin d) (Fin d) E :=
  fun p q => ∑ a, ((s a * M a p q : ℝ) : ℂ) • e a

theorem traceMatrix_apply (M : Fin N → Matrix (Fin d) (Fin d) ℝ) (s : Fin N → ℝ)
    (e : Fin N → E) (p q : Fin d) :
    traceMatrix M s e p q = ∑ a, ((s a * M a p q : ℝ) : ℂ) • e a :=
  rfl

/-- An algebra map applied entrywise to `Ω(e)` gives `Ω(f ∘ e)`. -/
theorem map_traceMatrix {E' : Type*} [Ring E'] [Algebra ℂ E'] (f : E →ₐ[ℂ] E')
    (M : Fin N → Matrix (Fin d) (Fin d) ℝ) (s : Fin N → ℝ) (e : Fin N → E) :
    (traceMatrix M s e).map f = traceMatrix M s (fun a => f (e a)) := by
  ext p q
  simp only [Matrix.map_apply, traceMatrix_apply, map_sum, map_smul]

/-- An algebra map commutes with traces of powers of a matrix. -/
theorem map_trace_pow {E' : Type*} [Ring E'] [Algebra ℂ E'] (f : E →ₐ[ℂ] E')
    (A : Matrix (Fin d) (Fin d) E) (m : ℕ) :
    f (A ^ m).trace = ((A.map f) ^ m).trace := by
  have h : (A.map f) ^ m = (A ^ m).map f := by
    change (f.mapMatrix A) ^ m = f.mapMatrix (A ^ m)
    rw [map_pow]
  rw [h]
  simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]

/-- The real scalar matrix `N₀` viewed in `E`. -/
noncomputable def realMatrix (N₀ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) E :=
  N₀.map fun r => algebraMap ℂ E (r : ℂ)

private theorem trace_realMatrix_mul_comm (N₀ : Matrix (Fin d) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin d) E) :
    (realMatrix N₀ * A).trace = (A * realMatrix N₀).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, realMatrix, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  exact Algebra.commutes _ _

/-- If `[diag x, Ω] = -[N, Ω]` for a real matrix `N`, then `x` commutes with every
`tr(Ωᵐ)`: indeed `diag x + N` commutes with `Ωᵐ`, and the trace of `[N, Ωᵐ]` vanishes since the
entries of `N` are central. -/
theorem commute_trace_pow_of_bracket {x : E} (N₀ : Matrix (Fin d) (Fin d) ℝ)
    {Ω : Matrix (Fin d) (Fin d) E}
    (h : Matrix.diagonal (fun _ => x) * Ω - Ω * Matrix.diagonal (fun _ => x) =
      -(realMatrix N₀ * Ω - Ω * realMatrix N₀)) (m : ℕ) :
    x * (Ω ^ m).trace = (Ω ^ m).trace * x := by
  set D : Matrix (Fin d) (Fin d) E := Matrix.diagonal fun _ => x
  set Nm : Matrix (Fin d) (Fin d) E := realMatrix N₀
  have hc : Commute (D + Nm) Ω := by
    change (D + Nm) * Ω = Ω * (D + Nm)
    rw [add_mul, mul_add]
    have h' := h
    rw [neg_sub] at h'
    calc D * Ω + Nm * Ω = (D * Ω - Ω * D) + (Nm * Ω + Ω * D) := by abel
      _ = (Ω * Nm - Nm * Ω) + (Nm * Ω + Ω * D) := by rw [h']
      _ = Ω * D + Ω * Nm := by abel
  have hm : (D + Nm) * Ω ^ m = Ω ^ m * (D + Nm) := (hc.pow_right m).eq
  have htr := congrArg Matrix.trace hm
  rw [add_mul, mul_add, Matrix.trace_add, Matrix.trace_add,
    trace_realMatrix_mul_comm N₀ (Ω ^ m)] at htr
  have hD : (D * Ω ^ m).trace = x * (Ω ^ m).trace := by
    simp only [D, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Finset.mul_sum]
  have hD' : (Ω ^ m * D).trace = (Ω ^ m).trace * x := by
    simp only [D, Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Finset.sum_mul]
  rw [hD, hD'] at htr
  exact add_right_cancel htr

/-- The combinatorial identity behind the invariance of `Ω`: if `sᵢ cⱼᵢ + sⱼ cᵢⱼ = 0`, then
`∑ₐ ∑ⱼ sₐ Mₐ cⱼₐ eⱼ + ∑ₐ ∑ⱼ sₐ cⱼₐ Mⱼ eₐ = 0` for any family of scalars `Mₐ`. -/
theorem sum_sign_antisymm_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W] (e : Fin N → W)
    (s : Fin N → ℝ) (c : Fin N → Fin N → ℝ) (μ : Fin N → ℝ)
    (h : ∀ i j, s i * c j i + s j * c i j = 0) :
    ∑ a, ∑ j, ((s a * μ a * c j a : ℝ) : ℂ) • e j +
      ∑ a, ∑ j, ((s a * c j a * μ j : ℝ) : ℂ) • e a = 0 := by
  have h2 : ∑ a, ∑ j, ((s a * c j a * μ j : ℝ) : ℂ) • e a =
      ∑ a, ∑ j, ((s j * c a j * μ a : ℝ) : ℂ) • e j := Finset.sum_comm
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← add_smul]
  have : (s a * μ a * c j a : ℝ) + s j * c a j * μ a = μ a * (s a * c j a + s j * c a j) := by
    ring
  rw [← Complex.ofReal_add, this, h a j, mul_zero, Complex.ofReal_zero, zero_smul]

end Matrix

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The matrix of left multiplication by an element of `𝔸` in the chosen basis
`Module.finBasis ℝ 𝔸`. -/
noncomputable def regularMatrix (x : 𝔸) :
    Matrix (Fin (Module.finrank ℝ 𝔸)) (Fin (Module.finrank ℝ 𝔸)) ℝ :=
  Algebra.leftMulMatrix (Module.finBasis ℝ 𝔸) x

omit [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] in
/-- The trace of a power of the regular matrix is the trace of left multiplication. -/
theorem regularMatrix_trace_pow (x : 𝔸) (m : ℕ) :
    (regularMatrix (𝔸 := 𝔸) x ^ m).trace = LinearMap.trace ℝ 𝔸 (LinearMap.mulLeft ℝ (x ^ m)) := by
  rw [regularMatrix, ← map_pow, Algebra.leftMulMatrix_apply,
    LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ 𝔸)]
  rfl

variable {R}

/-- The matrix `Ω = ∑ₐ sₐ (1 ⊗ Yₐ) M(Yₐ)` over the enveloping algebra `U(𝔤_ℂ)`, where `M` is the
regular representation of `𝔸`, for a family `Y` of `𝔤` and signs `s`. -/
noncomputable def envelopingTraceMatrix {N : ℕ} (Y : Fin N → R.lieAlgebra) (s : Fin N → ℝ) :
    Matrix (Fin (Module.finrank ℝ 𝔸)) (Fin (Module.finrank ℝ 𝔸))
      (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :=
  traceMatrix (fun a => regularMatrix ((Y a : R.lieAlgebra) : 𝔸)) s
    (fun a => UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Y a))

/-- The element `tr(Ωᵐ)` of `U(𝔤_ℂ)`. For an adapted orthonormal basis it is central
(`tracePowerElement_mem_envelopingCenter`). -/
noncomputable def tracePowerElement {N : ℕ} (Y : Fin N → R.lieAlgebra) (s : Fin N → ℝ)
    (m : ℕ) : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra :=
  (envelopingTraceMatrix Y s ^ m).trace

/-- **Traces of powers are central.** For a basis `Y` of `𝔤` orthonormal for `lieTraceForm`
and adapted to `𝔨₀ ⊕ 𝔭` with signs `s`, every `tr(Ωᵐ)` lies in `Z(𝔤_ℂ)`. -/
theorem tracePowerElement_mem_envelopingCenter {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    {s : Fin N → ℝ} (hY : InfinitesimalBound.IsAdapted Y s) (m : ℕ) :
    tracePowerElement Y s m ∈ R.envelopingCenter := by
  have hdag : ∀ a, R.dagger (Y a : 𝔸) = s a • (Y a : 𝔸) := fun a =>
    (R.dagger_eq_smul_of_adapted hY.adapted a).1
  have hs : ∀ a, s a * s a = 1 := fun a => (R.dagger_eq_smul_of_adapted hY.adapted a).2
  let e : Fin N → UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra :=
    fun a => UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Y a)
  have hreal : ∀ X : R.lieAlgebra,
      UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) * tracePowerElement Y s m =
        tracePowerElement Y s m * UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) := by
    intro X
    set x := UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) with hx
    let c : Fin N → Fin N → ℝ := fun j i => R.lieTraceForm (Y j) ⁅X, Y i⁆
    have hcomm : ∀ i, x * e i - e i * x = ∑ j, (c j i : ℂ) • e j := by
      intro i
      rw [hx, ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie,
        LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
      conv_lhs => rw [← Y.sum_repr ⁅X, Y i⁆]
      rw [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [R.one_tmul_smul, map_smul, repr_eq_lieTraceForm hY.orthonormal]
    have hbr : ∀ i, (X : 𝔸) * (Y i : 𝔸) - (Y i : 𝔸) * X = ∑ j, c j i • (Y j : 𝔸) := by
      intro i
      have h1 : ((⁅X, Y i⁆ : R.lieAlgebra) : 𝔸) = (X : 𝔸) * (Y i : 𝔸) - (Y i : 𝔸) * X := rfl
      rw [← h1]
      conv_lhs => rw [← Y.sum_repr ⁅X, Y i⁆]
      rw [coe_sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [repr_eq_lieTraceForm hY.orthonormal]
    have hM : ∀ i, regularMatrix (X : 𝔸) * regularMatrix (Y i : 𝔸) -
        regularMatrix (Y i : 𝔸) * regularMatrix (X : 𝔸) =
          ∑ j, c j i • regularMatrix (Y j : 𝔸) := by
      intro i
      simp only [regularMatrix, ← map_mul, ← map_sub, hbr i, map_sum, map_smul]
    apply commute_trace_pow_of_bracket (regularMatrix (X : 𝔸))
    ext p q
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, realMatrix, Matrix.map_apply, envelopingTraceMatrix, traceMatrix_apply]
    -- left side: `x Ω_pq - Ω_pq x`
    have hl : x * (∑ a, ((s a * regularMatrix (Y a : 𝔸) p q : ℝ) : ℂ) • e a) -
        (∑ a, ((s a * regularMatrix (Y a : 𝔸) p q : ℝ) : ℂ) • e a) * x =
          ∑ a, ∑ j, ((s a * regularMatrix (Y a : 𝔸) p q * c j a : ℝ) : ℂ) • e j := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hcomm a, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← Complex.ofReal_mul]
    -- right side: `[N, Ω]_pq`
    have hr : ∑ r, algebraMap ℂ _ ((regularMatrix (X : 𝔸) p r : ℝ) : ℂ) *
          (∑ a, ((s a * regularMatrix (Y a : 𝔸) r q : ℝ) : ℂ) • e a) -
        ∑ r, (∑ a, ((s a * regularMatrix (Y a : 𝔸) p r : ℝ) : ℂ) • e a) *
          algebraMap ℂ _ ((regularMatrix (X : 𝔸) r q : ℝ) : ℂ) =
          ∑ a, ∑ j, ((s a * c j a * regularMatrix (Y j : 𝔸) p q : ℝ) : ℂ) • e a := by
      have hentry : ∀ a, ((regularMatrix (X : 𝔸) * regularMatrix (Y a : 𝔸) -
          regularMatrix (Y a : 𝔸) * regularMatrix (X : 𝔸)) p q) =
            ∑ j, c j a * regularMatrix (Y j : 𝔸) p q := by
        intro a
        rw [hM a, Matrix.sum_apply]
        simp only [Matrix.smul_apply, smul_eq_mul]
      have hexp : ∀ a, ∑ r, (regularMatrix (X : 𝔸) p r * regularMatrix (Y a : 𝔸) r q -
          regularMatrix (Y a : 𝔸) p r * regularMatrix (X : 𝔸) r q) =
            ∑ j, c j a * regularMatrix (Y j : 𝔸) p q := by
        intro a
        rw [← hentry a, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
          Finset.sum_sub_distrib]
      calc _ = ∑ r, ∑ a, (((regularMatrix (X : 𝔸) p r * (s a * regularMatrix (Y a : 𝔸) r q) -
              (s a * regularMatrix (Y a : 𝔸) p r) * regularMatrix (X : 𝔸) r q : ℝ) : ℂ) • e a) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Complex.ofReal_sub, sub_smul, ← Algebra.smul_def, smul_smul, smul_mul_assoc,
              ← Algebra.commutes, ← Algebra.smul_def, smul_smul]
            congr 1 <;> congr 1 <;> push_cast <;> ring
        _ = ∑ a, ∑ r, (((s a * (regularMatrix (X : 𝔸) p r * regularMatrix (Y a : 𝔸) r q -
              regularMatrix (Y a : 𝔸) p r * regularMatrix (X : 𝔸) r q) : ℝ) : ℂ) • e a) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
            congr 2
            ring
        _ = _ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum, hexp a,
              Finset.mul_sum, Complex.ofReal_sum, Finset.sum_smul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_assoc]
    have hanti : ∀ i j, s i * c j i + s j * c i j = 0 := fun i j =>
      sign_mul_lieTraceForm_antisymm hdag hs X i j
    have key := sum_sign_antisymm_eq_zero e s c (fun a => regularMatrix (Y a : 𝔸) p q) hanti
    exact hl.trans ((eq_neg_of_add_eq_zero_left key).trans (congrArg Neg.neg hr.symm))
  apply Langlands.Archimedean.Kostant.mem_center_of_commute ℂ _
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul c X =>
    have hx : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hx, map_smul, smul_mul_assoc, mul_smul_comm, hreal X]
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]

/-- The matrix `∑ₐ sₐ M(Yₐ) (1 ⊗ Yₐ)` with entries in `𝔤_ℂ`, whose image under the inclusion
`𝔤_ℂ → U(𝔤_ℂ)` is `envelopingTraceMatrix Y s`. -/
noncomputable def generatorTraceMatrix {N : ℕ} (Y : Fin N → R.lieAlgebra) (s : Fin N → ℝ) :
    Matrix (Fin (Module.finrank ℝ 𝔸)) (Fin (Module.finrank ℝ 𝔸)) R.complexLieAlgebra :=
  fun p q => ∑ a, ((s a * regularMatrix ((Y a : R.lieAlgebra) : 𝔸) p q : ℝ) : ℂ) •
    ((1 : ℂ) ⊗ₜ[ℝ] Y a)

theorem envelopingTraceMatrix_eq_map {N : ℕ} (Y : Fin N → R.lieAlgebra) (s : Fin N → ℝ) :
    envelopingTraceMatrix Y s =
      (generatorTraceMatrix Y s).map (UniversalEnvelopingAlgebra.ι ℂ) := by
  ext p q
  simp only [envelopingTraceMatrix, traceMatrix_apply, generatorTraceMatrix, Matrix.map_apply,
    map_sum, map_smul]

/-- The element `tr(Ω̂ᵐ)` of the symmetric algebra `S(𝔤_ℂ)`, where `Ω̂` is the matrix
`generatorTraceMatrix Y s` viewed in `S(𝔤_ℂ)`: the image of `tr(Ωᵐ)` in degree `m`. -/
noncomputable def symbolTracePower {N : ℕ} (Y : Fin N → R.lieAlgebra) (s : Fin N → ℝ)
    (m : ℕ) : SymmetricAlgebra ℂ R.complexLieAlgebra :=
  Matrix.trace ((generatorTraceMatrix Y s).map (SymmetricAlgebra.ι ℂ R.complexLieAlgebra) ^ m)

end RealReductiveGroup

end Langlands.RealReductive
