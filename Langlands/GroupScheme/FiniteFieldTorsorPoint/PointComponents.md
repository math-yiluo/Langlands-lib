# Geometric connected components and the quotient on points

Let \(G\) be a commutative group scheme locally of finite type over a
field \(k\). Write \(c:G(\bar k)\to B\) for the quotient by the image of
\(G^0(\bar k)\), defined in `NeutralPoints`. For \(x\in G(\bar k)\),
`geometricPointComponent` regards \(x\) as a section of \(G_{\bar k}\)
over \(\bar k\) and takes the connected component of its underlying point.

`PointComponentsStatement` asserts that \(c\) is onto and that there
exist a bijection \(e:B\simeq\pi_0(G_{\bar k})\) of sets and an action
\(\rho\) of \(\mathrm{Gal}(\bar k/k)\) on \(B\) by group automorphisms
such that

* \(e(c(x))\) is the geometric component containing \(x\),
* \(c(gx)=\rho(g)c(x)\) for coefficient conjugation on points, and
* \(e(\rho(g)a)=g e(a)\) for the permutation `coefficientComponents`
  induced by the semilinear automorphism of the base change.

The statement also asserts finiteness of \(B\) when \(G\) is
quasi-compact over \(k\). The group law used on the component side of
the count is the quotient group law on \(B\).

This comparison explains the use of geometric components in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §8.1.6 and
§§8.1.9–13, pp. 138–140. Its geometric basis is that the neutral
component commutes with field extension, translation identifies its
cosets with components, and every component over the algebraic closure
contains a rational point there. For finite \(k\) one takes \(g\) to
be geometric Frobenius to obtain the automorphism on \(B\) used in
the coinvariants.
