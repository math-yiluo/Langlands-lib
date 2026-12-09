# Block scalars on representations of the uniform covered Levi

For the uniform shape with \(m\) blocks of size \(d\) and a map of extensions `mU` from the block
Levi cocycle, `kpUniformScalar D hd mU a i` is the lifted \(n\)-th power of the scalar \(a\in
F^\times\) in block \(i\) (`coveredLeviBlockScalarPower`), read on the standard covered Levi of the
uniform root set. These elements are central in the covered Levi, and on representations of
interest they act by scalars that distinguish the letters of a Jacquet word.

## Definitions and results

- `HasKPScalarAt hd mU a X i μ`: the block scalar of block `i` acts on `X` by the scalar `μ`.
- `HasKPScalarAt.of_iso`, `HasKPScalarAt.of_isSubquotient`: the property passes along isomorphisms
  and to subquotients.
- `HasKPScalarAt.eq_of_nontrivial`: on a nonzero representation the scalar is unique.
- `HasKPScalarAt.kpUniformWord`: on the block-permutation word `kpUniformWord X p`, block `i`
  carries the scalar of block `p i` of `X` (the lift of the permutation matrix conjugates the block
  scalars, `kpUniformPermutationLift_inv_conj_blockScalarPower`).
- `hasKPScalarAt_of_tensor`: on the reading of a metaplectic tensor product of the letters
  `lam i`, block `i` carries the scalar by which the lifted \(n\)-th power of \(a\) acts on
  `lam i`.

The block scalars play the role of the central characters of the letters in a Jacquet word in
Bernstein and Zelevinsky's description of Jacquet modules; on a cover the \(n\)-th powers of
scalars are used because they lie in the centre of the covered Levi. Kaplan, Lapid and Zou write
\(c'=2c+1\) for the determinant-twist parameter \(c\) (§4.1, p. 1061); by their Lemma 4.1(5),
relation (4.3e), p. 1063, the commutator of
\(z=\mathrm{diag}(\lambda_1I_{r_1},\dots,\lambda_kI_{r_k})\) with \(g=\mathrm{diag}(g_1,\dots,g_k)\) is
\(\prod_i(\lambda_i,\det(g)^{r_ic'}\det(g_i)^{-1})_n\), with \(c'=2c+1\). The Library states the
same formula, by bimultiplicativity of the Hilbert symbol, as
`Langlands.KazhdanPatterson.commutatorCharacter_blockScalarToCenter` (module
`Langlands.Covering.KazhdanPatterson.CoveredLeviCenter`) with the exponent `2 * c + 1`. Each
factor is trivial when \(\lambda_i\) is an \(n\)-th power, since the \(n\)-th Hilbert symbol
is trivial when one argument is an \(n\)-th power; hence the lifted \(n\)-th powers of block
scalars are central.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), §4 (metaplectic tensor products), in particular §4.1 (the notation \(c'=2c+1\), p. 1061) and Lemma 4.1(5), relation (4.3e), p. 1063.
