# Weyl's unitary trick for `𝔰𝔩_n(ℂ)`

This module states that every irreducible finite-dimensional complex representation of
`𝔰𝔩_n(ℂ)` carries an inner product for which the compact real form `𝔰𝔲(n)` acts by
skew-Hermitian operators (`SpecialLinearUnitaryTrickStatement`, namespace
`Langlands.Archimedean`). It does not prove the statement.

## Source

B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*,
2nd ed., Graduate Texts in Mathematics 222, Springer, 2015 (printed pages; PDF pages of the
central-library copy in parentheses):

- Theorem 5.6 (p. 119, PDF p. 129): if `G` and `H` are matrix Lie groups with Lie algebras
  `𝔤` and `𝔥`, `G` is simply connected and `φ : 𝔤 → 𝔥` is a Lie algebra homomorphism, there
  is a unique Lie group homomorphism `Φ : G → H` with `Φ(e^X) = e^{φ(X)}` for all `X ∈ 𝔤`.
- Proposition 13.11 (p. 378, PDF p. 382): `SU(n)` is simply connected for all `n ≥ 2`.
- Theorem 4.28 (p. 92, PDF p. 103) and its proof (pp. 93–94, PDF pp. 104–105): for a compact
  matrix Lie group `G` and a finite-dimensional representation `Π` of `G` on `V`, averaging an
  arbitrary inner product `⟨·, ·⟩` over `G`, `⟨v, w⟩_G = ∫_G ⟨Π(A) v, Π(A) w⟩ α(A)`, gives a
  `G`-invariant inner product (the argument the text calls Weyl's unitarian trick).
- Proposition 4.8 (p. 80, PDF p. 91): if `Π` is a unitary representation of a matrix Lie group
  `G` on a finite-dimensional inner product space and `π` is the associated representation of
  its Lie algebra, then `π(X)` is skew self-adjoint for every `X ∈ 𝔤`.

## Statement

`SpecialLinearUnitaryTrickStatement`: for every `n`, every finite-dimensional complex vector
space `F` and every Lie algebra homomorphism `σ : 𝔰𝔩_n(ℂ) → End_ℂ(F)` that is irreducible
(`IsIrreducibleLieRepresentation σ`, from the module
`Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement`), there is an
inner product `h : InnerProductSpace.Core ℂ F` (positive definite Hermitian, conjugate-linear
in the first argument, the Mathlib convention) such that

`h(σ(X) u, w) + h(u, σ(X) w) = 0`

for all `u, w ∈ F` and every `X ∈ 𝔰𝔩_n(ℂ)` with `Xᴴ = -X`.

Here `𝔰𝔩_n(ℂ)` is Mathlib's `LieAlgebra.SpecialLinear.sl (Fin n) ℂ`, the trace-zero
`n × n` complex matrices, and `Xᴴ` is the conjugate transpose. The elements `X` with
`Xᴴ = -X` are the elements of `𝔰𝔲(n)`, the Lie algebra of `SU(n)`; the identity says that
each `σ(X)`, `X ∈ 𝔰𝔲(n)`, is skew-Hermitian for `h`. The condition does not depend on which
argument of `h` is conjugate-linear.

## How it follows from the source

For `n ≤ 1` the Lie algebra `𝔰𝔩_n(ℂ)` is zero, so `σ = 0`, and any inner product on `F`
(which exists since `F` is finite-dimensional) satisfies the identity.

Let `n ≥ 2`. The real Lie algebra `𝔰𝔲(n)` sits in `𝔰𝔩_n(ℂ)`, and restricting `σ` to it
gives a Lie algebra homomorphism `𝔰𝔲(n) → 𝔤𝔩(F)`; after choosing a basis of `F`, the target
is the Lie algebra of the matrix Lie group `GL(F)`. Since `SU(n)` is simply connected
(Proposition 13.11), Theorem 5.6 gives a Lie group homomorphism `Π : SU(n) → GL(F)` with
`Π(e^X) = e^{σ(X)}`, so the representation of `𝔰𝔲(n)` associated with `Π` is the restriction
of `σ`. Since `SU(n)` is compact, the proof of Theorem 4.28 gives an inner product on `F` for
which `Π` is unitary, and Proposition 4.8 shows that `σ(X)` is skew self-adjoint for this
inner product for every `X ∈ 𝔰𝔲(n)`. This is the statement.

The argument does not use the irreducibility of `σ`; the statement keeps the hypothesis, which
holds in its applications to irreducible coefficient modules.
