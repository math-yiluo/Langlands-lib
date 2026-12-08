# Exchange and product statements for Lang maps

For an automorphism \(\phi\) of a group \(K\), the Lang map sends \(b\) to
\(b^{-1}\phi(b)\). `LangSurjectiveExchangeStatement` uses the automorphism
`langExchangeAut φ ι` of \(K\times K\), given by
\((x,y)\mapsto(\iota(y),\iota^{-1}(\phi(x)))\). If \(\phi\) and \(\iota\)
commute and the Lang map for \(\phi\) is onto, its square acts by \(\phi\) on
both factors and the Lang maps for the exchange and its square are onto.
`LangSurjectivePiStatement` asserts the componentwise form for a dependent
product of groups. It applies to arbitrary index types, including finite ones.
`LangProductStatement` is the conjunction.

For the exchanged pair in U4, these assertions express Kottwitz's conditions
(a), (b), and (c) with extension degree \(l=2\) when \(K=GL_n(\widehat{\mathcal O})\)
and \(\phi\) is its arithmetic Frobenius. The statements are group-theoretic
consequences of the Lang equation considered in R. E. Kottwitz, *Base change for
unit elements of Hecke algebras*, Compositio Math. 60 (1986), §1, printed p. 240
(`kottwitz-1986-base-change-unit-elements`, SHA-256
`c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`).
