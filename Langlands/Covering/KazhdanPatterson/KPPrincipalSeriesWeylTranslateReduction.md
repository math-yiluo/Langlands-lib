# Reduction of Weyl-translate isomorphisms to adjacent transpositions

The module `Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeylTranslateReduction`
reduces `KPPrincipalSeriesWeylTranslateStatement` to its rank-one case, the
case of an adjacent transposition.

## The rank-one proposition

`KPSimpleWeylTranslateAtCover D ε hn H c hA hσ` is stated at one cover
\(\sigma\) of \(\mathrm{GL}_r(F)\) whose diagonal restriction is the torus
pairing `torusPairing H c`, with an open local splitting `D` and a faithful
coefficient character `ε`. It says: for every inducing datum \(P\) (a
`KPPrincipalSeriesCharacter`, with central character \(\omega\)), every pair of
positions \(i,j\) with \(j=i+1\) such that the root character \(\omega_{ij}\)
(`kpRootPowerCharacter`) differs from the absolute value
`kpAbsoluteValueCharacter F` and from its inverse, and every lift \(g\) of the
permutation matrix of the transposition \((i\,j)\), the genuine principal
series of \(P\) and of its twist `P.weylTwist hg` are isomorphic.

`KPSimpleWeylTranslateStatement` asserts this proposition for the
parameter-\(c\) Kazhdan–Patterson cover `steinbergKPCocycle hc ψ n hn hA H c`
with its normalized diagonal formula, for every open local splitting and
faithful coefficient character. Its binders are those of
`KPPrincipalSeriesWeylTranslateStatement` up to `D` and `ε`, without the
hypothesis \(r>0\).

## Results

- `nonempty_principalSeries_iso_of_kpWeylTwist`: at a fixed cover, assume
  `KPSimpleWeylTranslateAtCover`. If the central character \(\omega\) of
  \(P\) is non-resonant at every pair of distinct positions
  (`IsKPRootNonresonant`), \(g\) lifts the permutation matrix of some \(w\),
  and the central character of \(Q\) is `kpWeylTwist σ hg ω`, then the
  genuine principal series of \(P\) and \(Q\) are isomorphic.
- `kpPrincipalSeriesWeylTranslate_of_simple`: `KPSimpleWeylTranslateStatement`
  implies `KPPrincipalSeriesWeylTranslateStatement`.

## Proof

For \(r=0\) the permutation is trivial, its twist is the identity
(`kpWeylTwist_one`), and `KPPrincipalSeriesCharacter.nonempty_principalSeries_iso`
applies directly. For \(r=s+1\), write \(w\) as the product of the simple
transpositions of a word \(l\) (`weylReducedWord_prod`) and induct on \(l\),
for all \(P\), \(Q\), \(w\) and \(g\) at once.

- Empty word: \(w=1\), and the central characters of \(P\) and \(Q\) agree, so
  `nonempty_principalSeries_iso` applies.
- Word \(a::l\): choose lifts \(g_2\) of the permutation matrix of the product
  of \(l\) and \(g_1\) of the simple transposition \(s_a\) of the positions
  \(a,a+1\). Put \(R=\) `P.weylTwist hg₂`. The induction hypothesis gives
  \(V(P)\cong V(R)\). The central character of \(R\) is again non-resonant
  (`IsKPRootNonresonant.kpWeylTwist`), so its root character at \((a,a+1)\)
  is not \(|\cdot|^{\pm1}\), and the rank-one proposition gives
  \(V(R)\cong V(R\text{.weylTwist }hg_1)\). By `kpWeylTwist_kpWeylTwist`
  the central character of the latter is the twist of \(\omega\) by
  \(g_1g_2\). Since \(g_1g_2\) and \(g\) lie over the same permutation
  matrix, the twists agree (`kpWeylTwist_eq`), so this is the central
  character of \(Q\), and `nonempty_principalSeries_iso` gives the last
  isomorphism.

Finally, `kpPrincipalSeriesWeylTranslate_of_simple` packages the two
characters \(\omega_1',\omega_2'\) of the common subgroup \(\Omega\) as
inducing data \(P,Q\), turns the root condition for \(i<j\) into
`IsKPRootNonresonant` by `isKPRootNonresonant_iff`, and applies the previous
result.

## Relation to the source

Kazhdan and Patterson (proof of Corollary I.2.8, printed p. 71, PDF p. 38)
deduce the isomorphism \(V(\omega')\cong V({}^{w}\omega')\) from the
composition law of Theorem I.2.6 for the renormalized intertwining
operators, whose proof (pp. 67–71) reduces to simple reflections and a
rank-one computation. The module isolates that reduction step: it chains
isomorphisms along a word in the simple transpositions, using that the root
condition for all roots is invariant under Weyl twists, and that the class
of \(V(\omega')\) depends only on the central character (p. 58). It does not
contain the rank-one isomorphism itself.

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770).
