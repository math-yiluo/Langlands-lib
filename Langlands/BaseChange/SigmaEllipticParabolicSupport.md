# Twisted conjugates of proper parabolics and σ-ellipticity

Module `Langlands.BaseChange.SigmaEllipticParabolicSupport`, declaration
`Langlands.BaseChange.not_isSigmaElliptic_twistedConj_parabolic`.

## Statement

Let `E/F` be a cyclic extension of degree `l` with generator `σ` (`IsCyclicAlgebra σ l`; no
topology is involved), `B` a block shape of `n` with at least two blocks, `p` an element of the
standard upper block parabolic `B.parabolic E` and `x ∈ GL_n(E)`. Then
`x⁻¹ p σ(x)` (with `σ` acting entrywise, `entrywiseAut σ n`) is not σ-elliptic
(`IsSigmaElliptic σ l`): it is norm-associated with no regular elliptic element of `GL_n(F)`.

## Proof

Suppose `γ ∈ GL_n(F)` is regular elliptic and norm-associated with `x⁻¹ p σ(x)`.

1. **The norm of a twisted conjugate.** By `cyclicNorm_twistedConj` and `σ^l = 1`
   (`IsCyclicAlgebra.pow_eq_one`), the cyclic norm of `x⁻¹ p σ(x)` is conjugate to the cyclic
   norm of `p`, so the two have the same characteristic polynomial (`charpoly_conj`).
2. **Block factorization.** The cyclic norm of `p` is the parabolic element
   `TwistedLocalDescent.parabolicCyclicNorm σ B l p`. By `TwistedLocalDescent.charpoly_parabolic`
   its characteristic polynomial is the product of those of its diagonal blocks, and by
   `TwistedLocalDescent.leviProjection_parabolicCyclicNorm` these blocks are the cyclic norms of
   the diagonal blocks of `p`.
3. **Rational factors.** By the first part of `cyclicNormLemma`, the cyclic norm of each diagonal
   block of `p` is conjugate to an element `mᵢ ∈ GL_{nᵢ}(F)`. Since base change commutes with
   characteristic polynomials (`TwistedLocalDescent.charpoly_baseChange`) and `F → E` is
   injective, steps 1–3 give `charpoly(γ) = ∏ᵢ charpoly(mᵢ)` in `F[X]`.
4. **Reducibility.** Each block has positive size, so each `charpoly(mᵢ)` has positive degree
   and is not a unit. Write the product as the factor at the first block times the product over
   the other blocks; the latter is divisible by the factor at the second block, so it is not a
   unit either. This contradicts the irreducibility of `charpoly(γ)` required by
   `IsRegularElliptic`.

## Provenance

This is the algebraic support obstruction behind the vanishing, outside the σ-regular elements
whose norm meets a proper Levi subgroup, of twisted characters of proper parabolic inductions:
Henniart–Lemaire (2011), II.4.5 (3) (printed pp. 86–88), used on the σ-elliptic set in the proof
of II.5.8, Lemme (printed p. 106). The block factorization of steps 2–3 is the same norm
calculation as in `TwistedLocalDescent.exists_levi_twistedConj_of_parabolic` (module
`Langlands.BaseChange.TwistedLocalDescent.Classification`).
