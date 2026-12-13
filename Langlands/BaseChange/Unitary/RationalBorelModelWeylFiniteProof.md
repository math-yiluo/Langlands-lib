# Finiteness of the point Weyl group of a rational Borel model

`Langlands.BaseChange.Unitary.PrincipalSeries.rationalBorelModelWeylFinite`
proves `RationalBorelModelWeylFinite R M RM` for every rational Borel model
`M` and rational root model `RM` over the given nonarchimedean local field
\(k\). The group `B.W` is the normalizer of `B.borel.M` in `G` modulo its
full centralizer.

Write \(\mathbf G\) for `M.group`, \(T\) for the Borel's maximal torus and
\(S\subseteq T\) for the split torus of `RM`. The inclusion `RM.splitInclusion`
is maximal split by `RM.isMaximalSplitTorus_splitInclusion`. Applying
`IsConnectedReductive.finite_relativeWeylGroup` to `M.reductive` and this
inclusion proves finiteness of
\[
  N_{\mathbf G}(S)(k)/Z_{\mathbf G}(S)(k).
\]
The comparison `RM.relativeWeylEquiv` in `RationalRelativeWeylCoordinates`
identifies this quotient with `B.W`. It uses that the centralizer of \(S\)
is \(T\) and compares the normalizer of \(S\) on rational points with the
abstract normalizer of \(T(k)\) via `M.points`. The proof applies
`Finite.of_surjective` to the forward direction of this equivalence.

For the relative Weyl group and its finiteness see T. A. Springer,
*Linear Algebraic Groups*, second edition (1998), §15.3.1, printed
pp. 256–257. Springer assumes a nontrivial maximal split torus in that
discussion. The Lean finiteness theorem uses faithfulness on the rational root span and
finiteness of the permutation action on the relative roots. It also covers
the trivial split torus.
