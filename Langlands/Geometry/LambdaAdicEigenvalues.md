# Eigenvalue algebra for λ-adic Frobenius operators

The module `Langlands.Geometry.LambdaAdicEigenvalues` collects elementary facts
of linear algebra and field theory that move eigenvalues between a Frobenius
operator on a `ℚ̄_ℓ`-vector space and an operator on an integral `λ`-adic
module, extended to `ℂ` along an embedding `ι : K → ℂ` of its fraction field. It
is internal and asserts no result from the literature. All declarations are in
the namespace `Langlands.Geometry.LambdaAdicEigenvalues`.

## Embeddings

- `exists_ringHom_comp_algebraMap_eq`: if `L` is algebraic over `K` and `M` is
  algebraically closed, every ring map `ι : K →+* M` is `ι' ∘ algebraMap K L`
  for some `ι' : L →+* M`. Proof: Mathlib's `IsAlgClosed.lift` for the
  `K`-algebra structure of `M` given by `ι`.
- `exists_ringHom_complex_comp_eq`: let `e : K →+* ℚ̄_ℓ` be a ring map whose
  image contains the image of `ℚ_ℓ`. Every `ι : K →+* ℂ` is `ι' ∘ e` for some
  `ι' : ℚ̄_ℓ →+* ℂ`. Proof: `ℚ̄_ℓ = PadicAlgCl ℓ` is algebraic over `ℚ_ℓ`. A
  nonzero polynomial over `ℚ_ℓ` that kills `x ∈ ℚ̄_ℓ` has coefficients in the
  image of `e`, so it lifts to a nonzero polynomial over `K`
  (`Polynomial.lifts_iff_coeff_lifts`). So `ℚ̄_ℓ` is algebraic over `K` through
  `e`, and the previous result applies.

## Eigenvalues

- `exists_hasEigenvalue_pow_eq`: over an algebraically closed field `K`, for an
  endomorphism `f` of a finite-dimensional space and `j > 0`, every eigenvalue
  of `f ^ j` is `β ^ j` for an eigenvalue `β` of `f`. Proof: eigenvalues are
  the spectrum in finite dimension (`Module.End.hasEigenvalue_iff_mem_spectrum`),
  and the spectrum of `f ^ j` is the image of the spectrum of `f` under
  `β ↦ β ^ j` (`spectrum.map_pow_of_pos`).
- `aeval_baseChange`: for an endomorphism `f` of an `R`-module `M`, an
  `R`-algebra `A` and `P ∈ R[X]`, evaluating the image of `P` in `A[X]` at
  `f.baseChange A` gives `(P(f)).baseChange A`. Proof: scalar extension is the
  `R`-algebra map `Module.End.baseChangeHom`, and `aeval` commutes with
  algebra maps (`Polynomial.aeval_algHom_apply`, `Polynomial.aeval_map_algebraMap`).
- `isRoot_of_hasEigenvalue_of_aeval_eq_zero`: an eigenvalue `z` of an
  endomorphism `f` with `P(f) = 0` is a root of `P`. No finiteness is assumed.
  Proof: for an eigenvector `v`, `0 = P(f) v = P(z) v`
  (`Module.End.aeval_apply_of_hasEigenvector`) and `v ≠ 0`.
- `isRoot_of_hasEigenvalue_baseChange_of_aeval_eq_zero`: if `P(f) = 0` for an
  endomorphism `f` of an `R`-module, every eigenvalue of `f.baseChange A`, `A`
  a field over `R`, is a root of the image of `P` in `A[X]`. This combines the
  two previous results.

## Roots

- `exists_isRoot_map_eq_of_isRoot`: let `e : K →+* L` with `L` algebraically
  closed, `ι' : L →+* M` and `P ≠ 0` in `K[X]`. A root `z` of the image of `P`
  under `ι' ∘ e` is `ι' α` for a root `α` of the image of `P` under `e`. Proof:
  the image of `P` in `L[X]` splits, so the roots of its image under `ι'` are
  the images of its roots (`Polynomial.Splits.roots_map`).

These are the steps from "`P` kills the operator on `K ⊗ lim_n Hⁱ`" to "every
complex eigenvalue is `ι'` of a root of `P` in `ℚ̄_ℓ`". There the roots of `P`
are eigenvalues of a power `F ^ j` of a Frobenius on a finite-dimensional
`ℚ̄_ℓ`-space, hence `j`-th powers of eigenvalues of `F`.
