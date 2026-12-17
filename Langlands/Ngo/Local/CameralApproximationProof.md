# Proof of the approximation of cameral covers on a disc

This module proves `Langlands.Ngo.Local.CameralApproximationStatement`,
the form of B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), Lemma 3.5.2 (p. 44) stated in
`Langlands.Ngo.Local.CameralApproximation`, at all four universe
levels. The proof is a specialization: the uniform comparison with
prescribed reduction, its equivariance and its compatibility with base
change are all supplied by `DiscCoverApproximationStatement` for a
general finite flat family on the disc $S=\operatorname{Spec}k_v[[t]]$.
What remains is to check its hypotheses for the actual twisted cameral
cover.

## The reduction `of_statements`

`of_statements` derives `CameralApproximationStatement` from
`ToralTwistCoverStatement` and `DiscCoverApproximationStatement`. Fix
the data of the statement: the finite field $k$, the finite extension
$k_v$, the reduced root datum with a base in good characteristic, the
étale torsor $\rho$ over $S$ with the action $\alpha$, a twist `A`, a
twisted Weyl group `W` and an integral parameter $a$ that is generically
regular, witnessed by a map $u$ from the generic point to `A.regular`.

The disc approximation statement is applied with

- the group scheme $W$ := the underlying scheme of `W.group.X` with its
  structure map to $S$;
- the family $\pi$ := the cover `A.cover.left` from the twisted Cartan
  `A.space.bundle.left` to the twisted quotient `A.base.bundle.left`,
  whose structure map is `A.base.bundle.hom`;
- the operation `overFiberOperation A.cover W.action.hom` with the
  fibre-preservation proof `overFiberOperation_preserves`, which are
  exactly the operation and proof in the cameral statement;
- the parameter `a.left`.

Its hypotheses are verified as follows.

- The group scheme is finite by `W.finite` and flat because it is étale
  (`W.etale`), using `Etale.iff_flat_and_formallyUnramified`.
- `ToralTwistCoverStatement`, applied to $k$, the root datum, the base,
  the good characteristic hypothesis and the structure map
  `discStructure k kv` with $\rho$, $\alpha$ and `A`, gives that
  `A.cover.left` is finite and flat and that its restriction to
  `A.regular` is étale. Surjectivity is not used.
- The parameter is a section: `Over.w a` says that `a.left` followed by
  the structure map of the twisted quotient is the identity of $S$.
- The cameral cover at $a$ is étale over the generic point. This is
  `etale_generic_pullback` for the open `A.regular`, the étale
  restriction above and the factorization $u$ of the generic point
  `discGenericPoint kv` followed by `a.left` through `A.regular`. The
  generic point is by definition the spectrum map of
  $k_v[[t]]\to k_v((t))$ appearing in the disc statement.

The conclusion of the disc statement is then literally
`DiscCoverApproximation k kv (overFiberOperation A.cover W.action.hom) _ a.left`,
the conclusion of the cameral statement.

## The specialization `of_toralTwistCover`

`of_toralTwistCover` derives `CameralApproximationStatement` from
`ToralTwistCoverStatement` alone: it applies `of_statements` with the Library
theorem `Langlands.Ngo.Local.discCoverApproximation`, which proves
`DiscCoverApproximationStatement` in the module
`Langlands.Ngo.Local.DiscCoverApproximationProof`.

## The theorem `cameralApproximation`

`cameralApproximation` proves `CameralApproximationStatement` at all
universe levels `u, v, w, z`. It applies `of_toralTwistCover` to the
Library theorem `Langlands.Ngo.toralTwistCover`, which proves
`ToralTwistCoverStatement` in the module `Langlands.Ngo.ToralTwistCoverProof`.
