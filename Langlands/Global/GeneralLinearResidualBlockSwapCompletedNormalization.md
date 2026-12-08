# Comparison of partial and completed block-swap normalization

Let \(\Lambda\) be a completed pair \(L\)-function, \(L\) its partial
pair function and \(D\) the product of reciprocal \(L\)-factors
omitted from \(L\). Thus \(D\Lambda=L\) as meromorphic germs. Let
\(E\) be the epsilon factor.

`blockSwapOmittedScalar D E z` is
\[
\frac{D(z+1)}{D(z)E(z)}.
\]
`rankOneNormalizingScalar_meromorphicEq_omitted_mul` assumes that
\(\Lambda,E\) are meromorphic and that \(D\) is meromorphic with
nonzero germs. The completed rank-one scalar agrees as meromorphic
germs with the product of \(L(z)/L(z+1)\) and `blockSwapOmittedScalar`.
The proof uses the defining germ of the meromorphic normal form,
translates the identity \(D\Lambda=L\) by one, and cancels \(D\) at
both arguments on a punctured neighborhood.

`rankOneNormalizingScalar_meromorphicEq_of_completedPair` applies
this to the actual omitted denominator for a finite pair factor
choice and the real and complex archimedean factors.
`omittedPairDenominator_mul_meromorphicEq_partial` gives the
completion identity. The partial pair function has nonzero germs
by its far-right nonvanishing and the identity theorem, so the
completion identity also gives nonzero germs of \(D\).

## Comparison of evaluations

`blockSwapCompletedNormalization_meromorphicEq` takes a meromorphic
ordinary evaluation \(M\) and a meromorphic restricted evaluation
\(R\) such that \(M\) equals the partial Euler-product ratio times
\(R\) on a right half-plane. It assumes that \(D,E\) have nonzero
meromorphic germs and that \(R\) equals the omitted scalar times a
local normalized evaluation \(N\) as meromorphic germs. Then
\[
\frac{M(z)}{\operatorname{rankOneNormalizingScalar}(\Lambda,E)(z)}
\]
agrees with \(N\) as meromorphic germs. The partial normalization
comparison first identifies \(R\) using the common half-plane. The
completed scalar formula then reduces the quotient to \(R\) divided
by the omitted scalar, which is nonzero on the punctured
neighborhoods used in the proof.

## Origin

The local normalizing factor and the product over places are those
of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
ÉNS 22 (1989), §I.1, p. 607 and §II.1, pp. 643–644
(`moeglin-waldspurger-1989-residual-spectrum`). The comparison uses
the partial-to-completed pair identity and the right-half-plane
factorization of the ordinary block-swap evaluation.
