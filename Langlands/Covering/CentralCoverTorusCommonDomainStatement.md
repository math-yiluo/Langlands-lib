# A domain of holomorphy common to all finite levels for torus inducing data

`CoverTorusCommonDomainStatement` states that, for fixed inducing data on a
split torus Levi of a finite central covering, the Eisenstein series and the
intertwining operators of all compact-finite sections have continuations with
one domain of holomorphy. The domain is common to sections of every finite
level. The statement is the conjunction of
`CoverTorusEisensteinCommonDomainStatement` and
`CoverTorusIntertwiningCommonDomainStatement`. Its universe parameters are
those of `CoverSmoothEisensteinTheoremStatement`: `u` for the number field and
`v` for the covering group.

## Sections

`coverCompactFiniteTorusSections` consists of the sections in
`coverSmoothTorusSections` that are finite under the preimage in \(E\) of the
archimedean part \(K_\infty\) of the Iwasawa compact \(K\). This means that the
right translates by that preimage span a finite-dimensional space
(`IsInfiniteSubgroupFinite`). The space consists of the smooth automorphic
functions \(\varphi\) on
\(j_U(U(\mathbb A_F))\,\sigma(M(F))\backslash E\) with
\[
  \varphi(hg)=\chi(h)\,\delta_P(\pi h)^{1/2}\,\varphi(g)\qquad(h\in H).
\]
They are \(K_\infty\)-finite, and each has some finite level. The level is not
fixed, so the space contains sections of every finite level for the same
character \(\chi\). By the definitions,
`IsCoverSmoothAutomorphicFunctionOn` together with `IsInfiniteSubgroupFinite`
for this \(K_\infty\) are exactly the conditions of
`IsCoverAutomorphicFunctionOn`. These sections are therefore among the
sections to which `CoverEisensteinMeromorphicContinuationStatement` applies.

## The statements

The data and hypotheses are those of the split torus parts of
`CoverSmoothEisensteinSeriesStatement` and `CoverSmoothIntertwiningStatement`:

- a connected reductive group over a number field,
- a parabolic with a root presentation and a split torus Levi, together with an
  associated parabolic and a Weyl conjugation for the intertwining operators,
- a finite central covering with rational and unipotent lifts,
- a maximal compact subgroup of the adelic points that is an Iwasawa compact for
  the parabolics,
- an inducing character in the sense of `IsCoverTorusInducingCharacter` and
  its conjugate.

The presentation of the associated parabolic is kept in the data, as in
`CoverSmoothIntertwiningStatement`, although its regularity notion is not used.

- `CoverTorusEisensteinCommonDomainStatement` asserts
  `CoverSmoothEisensteinMeromorphicContinuationFor` for the compact-finite
  torus sections. Thus there are a family of continuations and one set \(D\)
  of parameters, open and dense in every linear coordinate system. For every
  compact-finite section \(\varphi\), whatever its level, the continuation of
  \(E(\varphi,\lambda)\) is meromorphic in linear coordinates with domain of
  holomorphy \(D\), and it agrees with the Eisenstein series for sufficiently
  regular \(\operatorname{Re}\lambda\). Its values on \(D\) are smooth
  automorphic functions. Near each point it is meromorphic into one Fréchet
  space `UniformGrowthFrechetSpace`, with regular set the inverse image of
  \(D\).
- `CoverTorusIntertwiningCommonDomainStatement` asserts
  `CoverSmoothIntertwiningMeromorphicContinuationFor` with the compact-finite
  torus sections for \(\chi\) as source and the smooth torus sections
  `coverSmoothTorusSections` for the conjugate character \(\chi'\) as target.
  The continuations of \(M(w,\lambda)\varphi\), for all compact-finite
  \(\varphi\) of every level, have one domain of holomorphy \(D\), and their
  values on \(D\) are smooth sections for \(\chi'\).

## Relation to the smooth statements

`coverTorusCommonDomain_of_smooth` proves that
`CoverSmoothEisensteinTheoremStatement` implies
`CoverTorusCommonDomainStatement`. Both continuation properties assert a
condition for every section of the source space. The source space here is
contained in that of the split torus parts of the smooth statements. The
target space of the intertwining operators is the same as there. The proof
reuses each continuation family and each domain supplied by the smooth
statements unchanged, and checks their properties on the smaller source
space: a compact-finite section is in particular a smooth section.

By this implication, a domain common to the compact-finite sections of all
finite levels is necessary for the split torus statements. It is the part of
those statements that does not concern smooth vectors at a fixed level.

One possible route from compact-finite to smooth sections uses
Bernstein–Krötz Theorems 11.6 and 11.7 (arXiv v3, §11.3, pp.48–49). Their
setting is a linear real reductive group (§4, p.20). Theorem 11.6 concerns a
representation induced from an irreducible unitarizable Harish-Chandra module
of a Levi factor, realized in its compact model. For parameters in a compact
set, it writes every smooth vector \(v\) as
\(\Pi_{\sigma,\lambda}(f(\lambda,v))\,\xi\). Here \(\xi\) is one fixed
compact-finite vector, and the Schwartz function \(f(\lambda,v)\) on the group
depends holomorphically on \(\lambda\). Theorem 11.7 transfers holomorphy
along such preimages. It applies to a holomorphic family of
\((\mathfrak g,K)\)-maps into the smooth vectors of a Banach representation.
For sections of a fixed finite level on a covering, this route would need
three further inputs. The first is an equivariant Banach realization of the
Eisenstein series or intertwining operators of that level, as in
Theorem 11.7. The second, for genuine data on an archimedean covering group
that is not linear, is a lifting statement for that covering group. The
third is a reduction of the inducing data of that level to the form required
by Theorem 11.6. Under these assumptions, the smooth sections of that level
would be holomorphic wherever the compact-finite sections used as seeds are.
The argument fixes the level. A domain common to all levels would still need
one domain serving the compact-finite sections of all levels, which is
`CoverTorusCommonDomainStatement`. The Markdown of
`CentralCoverSmoothEisensteinStatements` discusses these additional inputs
in its section on the passage from archimedean holomorphic lifting.

## Mathematical content

Bernstein–Lapid, Theorem 2.3 (1), (3) and (6) and the corollary on p.226,
continue the Eisenstein series and intertwining operators of one
compact-finite section. Locally the singularities lie on finitely many root
hyperplanes \(\langle\lambda,\beta^\vee\rangle=c\), but the constants \(c\)
depend on the section. The common domain is not a formal consequence of these
statements. For each root \(\beta\), consider the constants \(c\) of the
singular hyperplanes of the sections of all levels. A domain common to all
levels requires that the closure of this set of constants have empty interior
in \(\mathbb C\). Conversely, given the root-hyperplane form of the
singularities, this condition yields a common domain for the pointwise
continuations.

The constants can accumulate. Take the identity covering of
\(\mathrm{GL}_2\) over \(\mathbb Q\), the Borel subgroup and the trivial
character. Use the coordinate \(s=\langle\lambda,\alpha^\vee\rangle\) for the
simple root \(\alpha\). The unramified intertwining factor at a prime \(p\) is
then \(\zeta_p(s)/\zeta_p(s+1)\). Let \(\varphi\) be
spherical outside \(p\) and of weight \(0\) at the archimedean place, with
Iwahori-fixed component \(\varphi_p\) at \(p\). Then
\[
  M(w,s)\varphi=\frac{\Lambda(s)}{\Lambda(s+1)}\,
  \bigl(N_p(s)\varphi_p\otimes\varphi^{p}\bigr),
  \qquad
  N_p(s)=\frac{\zeta_p(s+1)}{\zeta_p(s)}\,M_p(w,s),
\]
where \(\Lambda\) is the completed Riemann zeta function and
\(\varphi^p\) is the product of the components of \(\varphi\) away from
\(p\). The normalized operator satisfies \(N_p(-s)N_p(s)=1\). It depends only on
\(p^{-s}\). On the Iwahori-fixed vectors, \(N_p(1)\) is a nonzero multiple of
\(M_p(w,1)\), whose kernel there is the line of Iwahori-fixed vectors of the
Steinberg subrepresentation. Hence \(N_p\) has a pole at
\(s=-1+2\pi ik/\log p\) for every integer \(k\), on some Iwahori-fixed
\(\varphi_p\). For \(k\ne0\) the scalar factor is finite and nonzero there,
so \(M(w,s)\varphi\) and the Eisenstein series \(E(\varphi,s)\) have poles at
these points. As \(p\) varies, they are dense in the line
\(\operatorname{Re}s=-1\). That line has empty interior, so this
accumulation does not exclude a common domain. It shows that a proof must
control the singular hyperplanes uniformly over the levels, in the sense of
the empty-interior criterion above. A sufficient kind of control is that, for
each root \(\beta\), the real parts of the constants \(c\) for the sections of
all levels lie in one finite set. The closure of the constants then lies in
finitely many vertical lines. A bound on the real parts alone does not
suffice, since constants with bounded real parts can be dense in a strip.

For the coverings of \(\mathrm{GL}_r\) of Kazhdan–Patterson, Theorem II.1.3
(p.111) gives such control on the closed positive chamber \(\Omega_+\).
Let \(f_0\) be a holomorphic family of sections over an open set containing
\(\Omega_+\). Then
\(\omega\mapsto\prod_{\alpha>0}L(\|\cdot\|_{\mathbb A}\,\omega_\alpha^n)\,E(g,\omega,f_0)\)
is analytic on \(\Omega_+\) outside the hyperplanes
\(T_\alpha=\{\omega:\omega_\alpha^n=\|\cdot\|_{\mathbb A}\}\) (\(\alpha>0\)).
Neither the hyperplanes nor the \(L\)-functions depend on the section or on
its level. The sections there are right \(K_{\mathbb A}\)-smooth functions of
arbitrary finite level, as in §II.1, pp.108–109.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein
  series*, J. Amer. Math. Soc. 37 (2024), pp.187–234. Theorem 2.3 (1), (3)
  and (6), p.191, and the corollary of §8.6, p.226.
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`,
  SHA256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
  [Journal article](https://doi.org/10.1090/jams/1020)
- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS
  59 (1984), §II.1, pp.107–111, especially Theorem II.1.3 on p.111.
  `kazhdan-patterson-1984-metaplectic-forms`,
  SHA256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
  [Journal article](https://doi.org/10.1007/BF02698770)
- J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of
  Harish-Chandra modules*, arXiv:0812.1684v3, §11.3, Theorem 11.6,
  pp.48–49, in arXiv pagination.
  `bernstein-kroetz-2014-smooth-frechet-globalizations-arxiv-v3`,
  SHA256 `f5f2e79d87532c9ac46389d7eb1606e0301eac0ba7c7972ab628e278e091ca3e`.
  [ArXiv v3](https://arxiv.org/abs/0812.1684v3)
