# Regular functions in the normalization of intertwining operators

The scalar in the normalization of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*,
§I.1, is written in `NormalizingFactor` as a quotient \(r = a/b\), where \(a\) is the
product of shifted Rankin–Selberg \(L\)-polynomials and \(b\) is the product of unshifted
\(L\)-polynomials times epsilon monomials. This module represents \(a\) and \(b\) as elements
of the regular function algebra used by `RationalFamily`.

## Regular function representatives

For a uniformizer \(\varpi\) and an integer \(k\), `pairRegular` evaluates a parameter
character at the product of the torus points with entries \(\varpi^k\) in coordinate \(i\)
and \(\varpi^{-k}\) in coordinate \(j\). At the parameter \(s\) this gives
\((q^{-(s_i-s_j)})^k\). The evaluation map is a \(\mathbb C\)-algebra homomorphism
(`regularEvalHom`), so polynomial evaluation and finite products construct the regular
functions for \(a\) and \(b\). In the numerator, multiplication by \(q^{-1}\) implements
the shift \(s_i-s_j \mapsto 1+s_i-s_j\).

For each inversion \((i,j)\), the two indices are distinct. A nonzero polynomial has
finitely many roots, whereas the real spectral points \(q^{-x}\) are distinct as \(x\)
varies. Choosing the two coordinates of \(s\) independently therefore gives a point where
the corresponding shifted \(L\)-polynomial does not vanish. The identity theorem makes
its nonvanishing locus open and dense. The finite intersection of these loci gives the
open dense nonvanishing locus of \(a\) in `isOpen_dense_normalizingNumerator`.

## Rescaling and factor multiplicativity

`RationalFamily.rescale` multiplies the denominator by a regular function \(a\) and the
numerator by the evaluation of a regular function \(b\). It multiplies each coefficient in
the compact chart by \(b\), preserving polynomiality. In `exists_isNormalizedPresentation_of_pairFactors`,
the Rankin–Selberg \(L\)-polynomials are nonzero. The nonvanishing loci of \(a\) and the
unnormalized denominator intersect, so their product is a valid denominator. The rescaled
family then satisfies the defining cleared equality for the normalized presentation.

`normalizingFactors_mul_of_length_additive` splits the inversion set of \(\tau\sigma\)
into the inversions of \(\sigma\) and the inversions of \(\tau\) pulled back by \(\sigma\).
Uniqueness of the block pair \(L\)-polynomials and epsilon factors identifies the factors
on each part. In the second part the blocks and the parameters are both reindexed by
\(\sigma^{-1}\). The product identity gives
\(a_{\tau\sigma}(s)=a_\sigma(s)a_\tau(\sigma s)\) and
\(b_{\tau\sigma}(s)=b_\sigma(s)b_\tau(\sigma s)\).
