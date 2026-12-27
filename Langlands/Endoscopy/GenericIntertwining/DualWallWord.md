# The return calculation with dual grades

This is a sufficient criterion for the two coefficient identities in `CoefficientWalls`. It uses AGIKMS v3, §§2.1–2.3 and §2.6 (S1′), in both directions of a chamber step. The point is to use one Weil–Deligne decomposition and allow two distinct integral calculations.

Let \(c\ne 0\) denote the slope of the forward word. A piece of weight \(j\) with pair \(A\) at \(jcz\) gives a piece of weight \(j\) with pair \(A^\vee\) at \(-jcz\). `WallPiece.dual_gamma` dualizes the direct sum, negates the exponents, and applies the direct-sum formula with the conjugate character. The continuity of the dual Weil action follows from that of the original action.

`WallWord.DualWord` specifies the reverse ordered steps. Their fields must recover the same multiset of reduced-root fields. The individual regraded gamma germs must agree with those of the dual pieces in some order at the reverse comparison point. The forward and reverse words can have different orders. In `DualWord.grades` the hypothesis on opposite weights identifies the reverse separating set by negation. For each forward weight an isomorphism of the contragredient pair with the pair at its negative identifies all three factors in the gamma expression, including the dual Euler factor. The proof permutes the scalar contributions and multiplies the dual direct-sum identities.

`DualWord.product` uses the local germ comparisons at the nonzero slope \(-c\) and the opposite-character identity for the Weyl constant. If the forward scale is \(a\), the reverse product is
\[
 a^{-1}\prod_{\beta\in N_R\setminus N_Q}
 \gamma_{\bar\psi}(A_\beta,s_\beta(z)),
\]
where \(N_R,N_Q\) here denote the sets of nilradical weights. Using the conjugate Weyl constant in (S1′) gives this scale without any hypothesis of trivial base-field sign.

`DualWord.tests` takes two ordered integral reductions on accumulating sets, one for the shifted forward operator and one for the operator at the inverse representative. It applies `WallWord.relation` to the first. For the second it intersects the reverse product germ with its own set of integral comparisons and applies `WallChart.return_iff`. The two tests are shared on the union of two connected domains containing neighborhoods of zero. The integral comparison loci themselves need no common point. Nonvanishing and generic admissibility and irreducibility are explicit hypotheses for the resulting `GammaTests`. The composition argument using those hypotheses is in `GammaTests.products`.
