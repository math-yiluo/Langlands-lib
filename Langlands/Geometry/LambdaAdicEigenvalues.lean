import Langlands.MathlibBase

/-! # Eigenvalue algebra for λ-adic Frobenius operators

Elementary facts used to pass from eigenvalues of a Frobenius operator on a `ℚ̄_ℓ`-vector space to
complex eigenvalues of an operator on an integral `λ`-adic module extended to `ℂ`:

* extension of embeddings into an algebraically closed field along an algebraic extension, and the
  case of `ℚ̄_ℓ` over a subfield containing `ℚ_ℓ`;
* the eigenvalues of `f ^ j` are the `j`-th powers of those of `f`, in finite dimension over an
  algebraically closed field;
* scalar extension of a linear endomorphism commutes with evaluation of polynomials, and an
  eigenvalue of an endomorphism killed by a polynomial `P` is a root of `P`;
* a complex root of `P` mapped along `ι' ∘ e` is the image under `ι'` of a root of `P` mapped
  along `e`, when the target of `e` is algebraically closed.
-/

noncomputable section

namespace Langlands.Geometry.LambdaAdicEigenvalues

open Polynomial

/-- **Extension of embeddings.** If `L` is algebraic over `K`, every ring map from `K` to an
algebraically closed field `M` extends to `L`. -/
theorem exists_ringHom_comp_algebraMap_eq {K L M : Type*} [Field K] [Field L] [Field M]
    [IsAlgClosed M] [Algebra K L] [Algebra.IsAlgebraic K L] (ι : K →+* M) :
    ∃ ι' : L →+* M, ι'.comp (algebraMap K L) = ι := by
  let : Algebra K M := ι.toAlgebra
  refine ⟨(IsAlgClosed.lift : L →ₐ[K] M).toRingHom, ?_⟩
  ext x
  exact (IsAlgClosed.lift : L →ₐ[K] M).commutes x

/-- **Extension of complex embeddings to `ℚ̄_ℓ`.** Let `e : K →+* ℚ̄_ℓ` be a ring map whose image
contains `ℚ_ℓ`. Every ring map `ι : K →+* ℂ` is `ι' ∘ e` for some `ι' : ℚ̄_ℓ →+* ℂ`: `ℚ̄_ℓ` is
algebraic over `ℚ_ℓ`, hence over the image of `e`. -/
theorem exists_ringHom_complex_comp_eq (ℓ : ℕ) [Fact ℓ.Prime] {K : Type*} [Field K]
    (e : K →+* PadicAlgCl ℓ) (he : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) x ∈ e.range)
    (ι : K →+* ℂ) : ∃ ι' : PadicAlgCl ℓ →+* ℂ, ι'.comp e = ι := by
  let : Algebra K (PadicAlgCl ℓ) := e.toAlgebra
  have : Algebra.IsAlgebraic K (PadicAlgCl ℓ) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[ℓ]) x
    have hlift : p.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) ∈ Polynomial.lifts e := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      obtain ⟨y, hy⟩ := he (p.coeff n)
      exact ⟨y, hy⟩
    obtain ⟨q, hq⟩ := hlift
    rw [Polynomial.coe_mapRingHom] at hq
    refine ⟨q, ?_, ?_⟩
    · rintro rfl
      rw [Polynomial.map_zero] at hq
      exact hp0 (Polynomial.map_injective _ (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective
        (by rw [← hq, Polynomial.map_zero]))
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      change Polynomial.eval x (q.map e) = 0
      rw [hq, Polynomial.eval_map, ← Polynomial.aeval_def, hpx]
  exact exists_ringHom_comp_algebraMap_eq ι

/-- **Eigenvalues of a power.** Over an algebraically closed field and in finite dimension, every
eigenvalue of `f ^ j`, `j > 0`, is the `j`-th power of an eigenvalue of `f` (spectral mapping,
`spectrum.map_pow_of_pos`). -/
theorem exists_hasEigenvalue_pow_eq {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) {j : ℕ} (hj : 0 < j) {γ : K}
    (h : (f ^ j).HasEigenvalue γ) : ∃ β : K, f.HasEigenvalue β ∧ β ^ j = γ := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.map_pow_of_pos f hj] at h
  obtain ⟨β, hβ, rfl⟩ := h
  exact ⟨β, Module.End.hasEigenvalue_iff_mem_spectrum.2 hβ, rfl⟩

/-- **Scalar extension commutes with evaluation of polynomials.** For an endomorphism `f` of an
`R`-module `M` and an `R`-algebra `A`, evaluating the image of `P` in `A[X]` at the scalar
extension `A ⊗ f` gives the scalar extension of `P(f)`. -/
theorem aeval_baseChange {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] (f : Module.End R M) (P : R[X]) :
    aeval (f.baseChange A) (P.map (algebraMap R A)) = (aeval f P).baseChange A := by
  rw [aeval_map_algebraMap]
  exact aeval_algHom_apply (Module.End.baseChangeHom R A M) f P

/-- An eigenvalue of an endomorphism killed by a polynomial `P` is a root of `P`. No finiteness
is needed. -/
theorem isRoot_of_hasEigenvalue_of_aeval_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {f : Module.End K V} {P : K[X]} (hP : aeval f P = 0) {z : K}
    (hz : f.HasEigenvalue z) : P.IsRoot z := by
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have h := Module.End.aeval_apply_of_hasEigenvector (p := P) hv
  rw [hP, LinearMap.zero_apply] at h
  exact (smul_eq_zero.1 h.symm).resolve_right hv.2

/-- **Eigenvalues of a scalar extension.** If `P(f) = 0` for an endomorphism `f` of an `R`-module
`M`, every eigenvalue of the scalar extension of `f` to a field `A` over `R` is a root of the image
of `P` in `A[X]`. -/
theorem isRoot_of_hasEigenvalue_baseChange_of_aeval_eq_zero {R A M : Type*} [CommRing R]
    [Field A] [Algebra R A] [AddCommGroup M] [Module R M] {f : Module.End R M} {P : R[X]}
    (hP : aeval f P = 0) {z : A} (hz : Module.End.HasEigenvalue (f.baseChange A) z) :
    (P.map (algebraMap R A)).IsRoot z :=
  isRoot_of_hasEigenvalue_of_aeval_eq_zero (by rw [aeval_baseChange, hP, LinearMap.baseChange_zero])
    hz

/-- **Roots along a factored embedding.** Let `e : K →+* L` with `L` algebraically closed,
`ι' : L →+* M` and `P ≠ 0` in `K[X]`. A root of the image of `P` under `ι' ∘ e` is `ι' α` for a root
`α` of the image of `P` under `e`. -/
theorem exists_isRoot_map_eq_of_isRoot {K L M : Type*} [Field K] [Field L] [Field M]
    [IsAlgClosed L] (e : K →+* L) (ι' : L →+* M) {P : K[X]} (hP : P ≠ 0) {z : M}
    (hz : (P.map (ι'.comp e)).IsRoot z) : ∃ α : L, (P.map e).IsRoot α ∧ ι' α = z := by
  have hPe : P.map e ≠ 0 := (Polynomial.map_ne_zero_iff e.injective).2 hP
  have hPι : (P.map e).map ι' ≠ 0 := (Polynomial.map_ne_zero_iff ι'.injective).2 hPe
  rw [← Polynomial.map_map] at hz
  have hmem : z ∈ ((P.map e).map ι').roots := (Polynomial.mem_roots hPι).2 hz
  rw [(IsAlgClosed.splits (P.map e)).roots_map ι', Multiset.mem_map] at hmem
  obtain ⟨α, hα, rfl⟩ := hmem
  exact ⟨α, (Polynomial.mem_roots hPe).1 hα, rfl⟩

end Langlands.Geometry.LambdaAdicEigenvalues
