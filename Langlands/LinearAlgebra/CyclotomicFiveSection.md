# Equivariant sections over `ℤ[ζ₅]`

Module: `Langlands.LinearAlgebra.CyclotomicFiveSection`.

The module states and proves `SumPowFiveSectionStatement` (theorem `sumPowFiveSection`, with
the underlying theorem `exists_section_of_sum_pow_five_eq_zero`), a splitting result for
modules over the ring of integers `ℤ[ζ₅]` of the fifth cyclotomic field.

## The statement

```lean
def SumPowFiveSectionStatement : Prop :=
  ∀ (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ N]
    [Module.IsTorsionFree ℤ N] (σM : M →ₗ[ℤ] M) (σN : N →ₗ[ℤ] N),
    ∑ i ∈ Finset.range 5, σM ^ i = 0 → ∑ i ∈ Finset.range 5, σN ^ i = 0 →
    ∀ φ : M →ₗ[ℤ] N, φ ∘ₗ σM = σN ∘ₗ φ → Function.Surjective φ →
      ∃ ψ : N →ₗ[ℤ] M, ψ ∘ₗ σN = σM ∘ₗ ψ ∧ φ ∘ₗ ψ = LinearMap.id
```

Let `M` and `N` be abelian groups with additive endomorphisms `σM`, `σN` such that
`1 + σ + σ² + σ³ + σ⁴ = 0` on each (`σ ^ 0 = 1` is the identity). Assume `N` is finitely
generated and torsion-free. Then every surjective additive map `φ : M → N` with
`φ ∘ σM = σN ∘ φ` has an additive section `ψ : N → M`, `φ ∘ ψ = id`, with
`ψ ∘ σN = σM ∘ ψ`.

In the application to tori, `σ` is the action of a generator of the Galois group `Γ` of a
cyclic extension of degree `5` on a character or cocharacter lattice. For a torus that is
anisotropic over the base field and split by that extension, the norm element
`1 + σ + ⋯ + σ⁴` acts by zero on these lattices, because its image consists of
`Γ`-invariant elements and there are none besides zero; an intertwining map is then the
same as a `ℤ[Γ]`-linear map.

## Mathematical origin

Platonov–Rapinchuk (Section 6.8, proof of Lemma 6.37, printed pp. 395–396) note that the
module `ℤ[Γ]/ℤe`, with `e = 1 + σ + ⋯ + σ⁴`, is the ring `ℤ[ζ₅]`, a principal ideal domain,
and that the cocharacter lattice of an anisotropic torus split by the cyclic quintic
extension is a module over it. They use this to compute `H¹`. The statement here records the
consequence used instead in the formalization: surjections onto such lattices split
equivariantly.

## Proof

Let `K` be a fifth cyclotomic field over `ℚ`; the theorem is proved for
`CyclotomicField 5 ℚ`.

1. `cyclotomicFive_minpoly`: the minimal polynomial over `ℤ` of the generator of the
   integral power basis `IsPrimitiveRoot.integralPowerBasis` of `𝓞 K` is the cyclotomic
   polynomial `Φ₅`. `aeval_cyclotomic_five` evaluates `Φ₅ = 1 + X + X² + X³ + X⁴`
   (`Polynomial.cyclotomic_prime`) at an element as the sum of its first five powers.
2. Hence `PowerBasis.lift` gives `ℤ`-algebra maps `𝓞 K → End(M)` and `𝓞 K → End(N)` sending
   the generator to `σM` and `σN`, and `M`, `N` become `𝓞 K`-modules (`Module.compHom`).
3. `comp_aeval_eq_of_comp_eq`: a map intertwining `σM` and `σN` intertwines every
   polynomial in them, so `φ` is `𝓞 K`-linear, since every element of `𝓞 K` is a polynomial
   in the generator (`PowerBasis.exists_eq_aeval'`).
4. `𝓞 K` is a principal ideal domain (`IsCyclotomicExtension.Rat.five_pid`). `N` is a
   finitely generated `𝓞 K`-module (`Module.Finite.of_restrictScalars_finite`), and it is
   torsion-free over `𝓞 K`: a nonzero `r` divides a nonzero integer `m`
   (`Ideal.under_ne_bot_of_algebraic_mem`), so `r • y = 0` gives `m • y = 0` and `y = 0`.
   Hence `N` is free (`Module.free_of_finite_type_torsion_free'`) and projective.
5. `Module.projective_lifting_property` lifts the identity of `N` along `φ` to an
   `𝓞 K`-linear `ψ` with `φ ∘ ψ = id`. Its linearity for the generator is
   `ψ ∘ σN = σM ∘ ψ`.

## Source

Platonov–Rapinchuk, *Algebraic Groups and Number Theory*, Section 6.8, proof of Lemma 6.37,
printed pp. 395–396 (one-based PDF pp. 405–406): the identification of `ℤ[Γ]/ℤe` with the
principal ideal domain `ℤ[ζ₅]`.
