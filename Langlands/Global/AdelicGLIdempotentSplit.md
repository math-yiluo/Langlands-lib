# Splitting adelic matrices along an idempotent adele

An idempotent adele \(E\) (\(E^2 = E\)) splits \(\mathrm{GL}_r(\mathbb A_F)\) into the part supported where
\(E = 1\) and the part supported where \(E = 0\). This module defines the restriction along \(E\) and
shows that the Iwasawa norms of \(g\) are products of the Iwasawa norms of its two parts. When \(E\) is the
indicator of a finite set \(S\) of places containing the infinite places, this separates the
contribution of \(S\) to the Iwasawa norms of an adelic matrix from the contribution of the places
outside \(S\).

Notation: `AdelicGL F n` is \(\mathrm{GL}_n(\mathbb A_F)\), `Adeles F` is
\(\mathbb A_F = \mathbb A_{F,\infty} \times \mathbb A_{F,f}\), so `E.1` and `E.2` are the infinite and finite
components of \(E\); `FiniteAdelicGL.integralAdeles F` is \(\hat{\mathcal O}_F\); `standardCompact F n`
is the standard maximal compact subgroup, unitary at the infinite places
(`standardInfiniteCompact`) and \(\mathrm{GL}_n(\hat{\mathcal O}_F)\) at the finite places
(`FiniteAdelicGL.standardIntegral`); `iwasawaNorm F n i g` is the idele norm of the \(i\)-th diagonal
entry of the upper triangular factor of an Iwasawa decomposition \(g = bk\).

## Definition

- `idempotentRestrict E hE` (for `hE : E * E = E`): the monoid endomorphism
  \(g \mapsto E\,g + (1 - E)\,1\) of `AdelicGL F n`, with inverse \(E\,g^{-1} + (1-E)\,1\).

## Results

- `one_sub_mul_one_sub_of_idempotent`, `one_sub_idempotent`: \(1 - E\) is idempotent.
- `idempotent_smul_add_mul`: for matrices over a commutative ring,
  \((E A + (1-E)1)(E B + (1-E)1) = E\,AB + (1-E)1\).
- `idempotent_smul_add_mul_compl`: \((E A + (1-E)1)((1-E) A + E\,1) = A\).
- `idempotentRestrict_val`, `idempotentRestrict_apply`, `fst_idempotentRestrict_apply`: the entries
  \(E\,g_{ij} + (1-E)\delta_{ij}\), and their infinite components.
- `idempotentRestrict_mul_compl`: \(g\) is the product of its restrictions along \(E\) and \(1 - E\).
- `idempotentRestrict_mem_upperTriangularSubgroup`: the restriction of an upper triangular matrix is
  upper triangular.
- `finite_idempotentRestrict_mem_standardIntegral`: if `E.2` is integral and the finite part of
  \(g\) lies in \(\mathrm{GL}_n(\hat{\mathcal O}_F)\), so does the finite part of its restriction.
- `infinite_idempotentRestrict_of_fst_eq_one`, `infinite_idempotentRestrict_of_fst_eq_zero`: if
  `E.1 = 1` the restriction has the same infinite part as \(g\); if `E.1 = 0` its infinite part is
  the identity.
- `idempotentRestrict_mem_standardCompact`: if `E.1 = 1` and `E.2` is integral, the restriction
  along \(E\) preserves `standardCompact F n`.
- `idempotentRestrict_mem_standardCompact_of_fst_eq_zero`: if `E.1 = 0` and `E.2` is integral, the
  restriction along \(E\) of a matrix whose finite part lies in \(\mathrm{GL}_n(\hat{\mathcal O}_F)\) lies
  in `standardCompact F n`.
- `iwasawaNorm_eq_mul_idempotentRestrict`: if `E.1 = 1` and `E.2` is integral, then for every
  \(i\) and \(g\),
  \[ \text{`iwasawaNorm F n i g`} = \text{`iwasawaNorm`}(E\text{-restriction of } g) \cdot
  \text{`iwasawaNorm`}((1-E)\text{-restriction of } g). \]

## Proofs

The matrix identities expand the products and use \(E^2 = E\), \(E(1-E) = (1-E)E = 0\) and
\((1-E)^2 = 1 - E\); they also give that the restriction is multiplicative and sends \(1\) to \(1\).
Below the diagonal the entries of the restriction are \(E \cdot 0 + (1-E) \cdot 0 = 0\). Integrality of
the finite part holds entry by entry, since \(\hat{\mathcal O}_F\) is a subring containing `E.2`, the
entries of \(g\) and \(g^{-1}\), and the entries of the identity matrix; the infinite components of
the entries are \(E_1 g_{ij} + (1 - E_1)\delta_{ij}\).

For the norms, write \(g = \beta\kappa\) with \(\beta\) upper triangular and \(\kappa\) in
`standardCompact F n` (`exists_isStandardIwasawaFactorization`). The restrictions of \(g\) are
\(R(\beta)R(\kappa)\) and \(R'(\beta)R'(\kappa)\) for \(R\), \(R'\) the restrictions along \(E\) and
\(1-E\); here \(R(\beta)\), \(R'(\beta)\) are upper triangular, \(R(\kappa)\) lies in the standard
compact subgroup, and so does \(R'(\kappa)\) because `(1 - E).1 = 0`. By
`iwasawaNorm_borel_mul_compact` the three norms are the values of the character
`upperTriangularNorm F n i` at \(\beta\), \(R(\beta)\) and \(R'(\beta)\), and
\(\beta = R(\beta)R'(\beta)\) in the upper triangular subgroup.
