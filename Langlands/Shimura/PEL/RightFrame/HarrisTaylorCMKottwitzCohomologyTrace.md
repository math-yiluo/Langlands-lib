# The automorphic cohomology trace for one Harris Shimura variety

`CMHarrisKottwitzAutomorphicCohomologyTraceStatement` is the alternating trace
identity for the automorphic cohomology of one copy of the complex Shimura
variety. It assumes that the central simple algebra of the Harris datum is a
division algebra and uses the ordinary level \(K_U\) associated to \(U\).
The coefficient representation is on a finite-dimensional \(K\)-vector space.

Let \(h=\sum_{g\in s}c(g)[K_UgK_U]\), with \(c(g)\in K\). At the split level
\(K_U=L_p\times K^{p_0}\) let \(f\) be a rational Hecke element of level \(L_p\).
The finite test \(\phi\) is the convolution of \(h\) with
\(f\otimes 1_{K^{p_0}}\), using coefficients in the extension \(R/K\) and the
embedding \(\iota:R\to\mathbf C\) extending the chosen embedding of \(K\).
The Hecke action on the degree-\(i\) automorphic cohomology is
`quotientDirectSumHeckeLocalOperator`, acting on the direct sum indexed by the
characters of the positive real scalars.

The coefficient representation \(\xi\) has real central character \(\chi\).
The real test \(f_\infty\) is centrally covariant for \(\chi\) and has normalized
trace \(\operatorname{ep}(P\otimes\xi)/N\) on the real representations with
central character \(\chi^{-1}\), where \(N\) is a positive integer. The measure
on the product \(G_1\times G(\mathbf A_f)\) uses the given Haar measure on \(G_1\)
and gives \(K_U\) volume one in the finite factor. For each geometric side
\(\Gamma\) of \(f_\infty\otimes\phi\) with this product measure, the proposition
asserts

\[
\sum_{i=0}^{2(n-1)}(-1)^i
  \operatorname{tr}(h\circ f\mid H^i_{\mathrm{aut}}(K_U,\xi))
    = N\,\Gamma.\mathrm{value}.
\]

## Mathematical origin

Kottwitz, *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, Inventiones Mathematicae **108** (1992), §§1, 3–5,
gives the ingredients for this one-copy identity. The trace formula (4.1),
p. 660, expresses the geometric side as a sum of traces in automorphic
representations, weighted by multiplicities. Central covariance selects the
inverse real central character in that sum. The assumed archimedean trace
identity has the form of Lemma 3.2, p. 659. The Matsushima decomposition on
p. 655 pairs relative Lie algebra cohomology at infinity with the finite
Hecke action. Alternating its degree weights and comparing with the
archimedean trace gives the weighting used in Lemma 4.2, pp. 660–661.
Equations (5.3)–(5.4), p. 663, express the resulting spectral sum, grouped by the
finite-adelic component. The Lean proposition uses the cohomology and
convolution operators at \(K_U\) before extracting a single finite-adelic
component.
