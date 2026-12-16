# Torus stabilizers of partial sums of pinned root vectors

For a split pinning \(p\) of an affine group scheme over a field \(k\),
`Langlands.Ngo.partialPrincipalPlus` is
\[
 e_S=\sum_{\alpha\in S}e_\alpha
\]
for a subset \(S\) of the simple roots. Here \(e_\alpha\) is the
pinned root vector. Taking all simple roots gives `principalPlus`.

`Langlands.Ngo.PartialPrincipalTorusStatement` says that \(e_S\) is
homogeneous of degree one in the height grading. On every test scheme,
a torus point \(t\) satisfying \(\alpha(t)=1\) for all \(\alpha\in S\)
maps into the Lie-element centralizer of \(e_S\). Conversely, for a
torus point over \(k\), membership in this centralizer implies all of
these equations.

This calculation is motivated by the reduction to the semisimple
part's centralizer in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §2.3, p. 32. In a standard Levi with simple roots \(S\), the
partial sum plays the role of the full pinned sum. The character
conditions identify which torus points centralize that sum and allow
cocharacters to be tested inside its centralizer.
