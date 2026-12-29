# Simultaneous local products from ordinary adelic tests

`HeckeLocalProductsStatement` derives the operator closure used in
`DihedralInterpolationStatement` from `HeckeCorrelationStatement`.
The application is the split dihedral comparison of Arthur, *The Endoscopic
Classification of Representations*, §3.3, p. 143, (3.3.9)–(3.3.10), with
Labesse and Langlands, *L-indistinguishability for SL(2)*, pp. 773–775,
Proposition 6.7.

Take an affine connected reductive group over a number field, with identity
twist, trivial central subgroup in the Hecke datum and identity automorphisms
at all places. Assume `ProductAt` on a finite set $S$. At any $v\in S$
choose a Haar measure $da$ on $G(F_v)$. Given a local test $p$ in the span
of adelic slices and $g\in G(F_v)$, the function
$$q(x)=\int p(a)\overline{p(x^{-1}ag)}\,da$$
belongs to this same space. For every unitary `TestAction` on the space
with this measure, the integrated operators satisfy
$$T(q)=T(p)\pi(g)T(p)^*.$$
The test $q$ precedes the choice of representation. In particular one test
serves the entire local list in the interpolation argument. No normalization
of the local measure or choice of a global representation is required.
