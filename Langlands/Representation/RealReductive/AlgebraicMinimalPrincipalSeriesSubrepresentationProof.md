# Casselman's algebraic subrepresentation theorem

`Langlands.RealReductive.algebraicMinimalPrincipalSeriesSubrepresentation`
proves `AlgebraicMinimalPrincipalSeriesSubrepresentationStatement`. Fix a minimal
parabolic pair $P$ of a group of inner type. An irreducible algebraic
$(\mathfrak g_\mathbb C,K)$-module $X$ with a specified infinitesimal character
embeds in the Harish-Chandra module of a minimal principal series for this
same $P$. The inducing representation can be taken in any universe `w'`,
independently of the universe `w` of $X$.

The proof applies `algebraicMinimalPrincipalSeriesSubrepresentationReduction`
with the following three theorems.

1. Irreducibility gives finite generation. The given infinitesimal character
   then yields admissibility by `centralCharacterAdmissibility`.
2. By `casselmanNilradicalQuotient`, the space $Q=X/\mathfrak n_\mathbb C X$
   is finite-dimensional and nonzero. Here Osborne's finite generation gives
   finite dimension, and the argument with matrix coefficient expansions gives
   nonvanishing. On $Q$ the actions of $M$ and $\mathfrak a$ commute. The
   reduction takes a simple joint quotient. Schur's lemma makes the split
   action scalar, with character $\mu$, so the quotient is irreducible under
   $M$ alone. Compactness gives a finite-dimensional unitary model $\sigma$.
3. For normalized induction choose $\nu=\mu-\rho$. The resulting surjection
   $S$ from $X$ to the space of $\sigma$ kills $\mathfrak n_\mathbb C X$ and
   has the required split character $\nu+\rho$. By `minimalPrincipalSeriesFrobenius`
   it gives an intertwiner $T$ into the Harish-Chandra module, represented in
   the compact picture by $k\mapsto S(k^{-1}x)$ for each $x$. If $T$ were
   zero, these continuous functions would vanish almost everywhere and hence
   everywhere by full support of Haar measure. Evaluation at the identity
   would give $S=0$. Thus $T$ is nonzero and its stable kernel is zero by
   irreducibility.

This is the deduction on printed p. 98 of N. R. Wallach, *Real Reductive
Groups I* (1988), using Corollary 3.7.2 (p. 96), Lemma 3.8.2 (pp. 97–98)
and Theorem 3.8.3 (pp. 98–100). The admissibility input corresponds to
Corollary 3.4.7 (p. 84). `CasselmanNilradicalQuotientProof` explains the
analytic proof of nonvanishing used here.
