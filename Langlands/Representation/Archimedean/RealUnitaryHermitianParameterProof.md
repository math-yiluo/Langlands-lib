# Hermitian symmetry of the real Langlands data

The theorem `realUnitaryLanglandsParameterHermitian` proves
`RealUnitaryLanglandsParameterHermitianStatement` at arbitrary carrier universe.
It applies `realUnitaryLanglandsParameterHermitian_of_unique` to
`realLanglandsQuotientUnique` at the same universe. The mathematical source is
the Langlands classification of `GL_n(ℝ)`, including Badulescu–Renard,
Theorem 3.3(i) and (iii). The statement pages give the source comparison.
[Hermitian symmetry](RealUnitaryHermitianParameterStatement.md) and
[Langlands quotient uniqueness](RealLanglandsQuotientUniqueStatement.md).

Write \(X(ds)\) for the compact-finite real standard module and \(V\) for the
irreducible unitarizable quotient, with quotient map \(A:X(ds)\to V\).
Apply the compact dual pairing to the list of dual blocks. Dualizing twice
returns \(ds\), so the pairing realizes the vectors of the dual-block
standard module as linear functionals on \(X(ds)\). These functionals are
compact-finite, and they separate \(X(ds)\). Admissibility and
`KFiniteDual.mem_of_separating` then give every compact-finite functional.

The positive invariant form \(b\) on \(V\) defines an injective conjugate-linear
map \(P:v\mapsto b(v,A(-))\) into the same dual space. Surjectivity of \(A\)
and definiteness of \(b\) give injectivity of \(P\). Conjugating the
dual-block standard module and keeping the induced weights gives the standard
module of `ds.map realHermitianBlock`. The identification uses the position
characters and the absolute weights in the Fourier conditions. It converts
the pairing map into a conjugate-linear map from this Hermitian standard
module with range containing \(P(V)\). The preimage of \(P(V)\) is stable, and
composing with \(P^{-1}\) gives a complex-linear equivariant surjection onto
\(V\). Compact invariance and infinitesimal skewness give equivariance.

The constituent permutation theorem moves this subquotient into the standard
module of `es = (ds.map realHermitianBlock).reverse`, which is in Langlands
order. Suppose the stable subspace giving the subquotient is proper. Strict
constituent dominance then says that the exponent list of \(ds\) is strictly
below that of \(es\). The rank-repeated exponent list of \(es\) is the
negated reverse of the one for \(ds\). Equal totals force their sum to be
zero, so the prefix sum for \(es\) at \(k\) equals the prefix sum for \(ds\)
at the complementary cut. The two dominance inequalities at complementary
cuts force equality, contradicting strict dominance.

Thus the stable subspace is the whole standard module of \(es\). Both ordered
lists have positive induced weights and give nonzero intertwiners into \(V\).
Langlands quotient uniqueness gives `ds.Perm es`, which yields
`ds.Perm (ds.map realHermitianBlock)` by the permutation for reversal.
