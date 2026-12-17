# Lifting torsion classes through an elliptic maximal torus

`ellipticProjection` proves [`EllipticProjectionStatement`](EllipticProjection.md).
Both conclusions assume `TorusFundamentalStatement`. They use the same lift,
constructed in `exists_torus_lift`.

Let $K$ be a separable closure of $F$ and $\Gamma=\operatorname{Gal}(K/F)$.
For the given elliptic maximal torus $i:T\hookrightarrow G$, write $U$ for
its preimage in the simply connected cover of the derived group. Set
$L=X_*(U_K)$ and $M=X_*(T_K)$, and let $j:L\to M$ be `a.corootMap K`.
Ellipticity says $L^\Gamma=0$.

## The coroot image in coinvariants

`coroot_torsion` takes a finite Galois splitting field $E/F$ of $U$ by
`torusFiniteGaloisSplitting` and embeds it in $K$. Extension of cocharacters
$e:X_*(U_E)\to L$ is bijective by `cocharacterLattice.towerExtension_bijective`.
By `cocharacterLattice.towerExtension_galois` it intertwines the actions along
the surjection $\Gamma\to D=\operatorname{Gal}(E/F)$.

For $\nu=e(v)$, the extended norm $e(\sum_{g\in D}gv)$ is fixed by
$\Gamma$, hence zero. The map $f:L\to M_\Gamma$ sending $\nu$ to $[j\nu]$
is invariant by `corootMap_galois`. Since each $g$ lifts to $\Gamma$,
$f(e(gv))=f(\nu)$. Applying $f$ to the extended norm gives
$|D|[j\nu]=0$. The lemma `torsion_of_finite_descent` carries out this
calculation for an invariant homomorphism.

## Lifting through the quotient

Compose $M\to M/j(L)$ with the comparison to the chosen presentation of
$\pi_1(G)$. By `algebraicFundamentalGroupComparison` the comparison is
bijective and equivariant, so the resulting map $p:M\to\pi_1(G)$ is an
equivariant surjection with kernel $j(L)$.

Take a torsion class $b$ in $\pi_1(G)_\Gamma$ and choose $x\in M$ such
that $[p(x)]=b$. If $nb=0$ for $n\ne 0$, then $p(nx)$ belongs to the
span of the differences $\sigma y-y$. Each difference lifts to one in
$M$ by lifting $y$ through $p$. Thus there is $w$ in the span of the
differences in $M$ with $p(w)=p(nx)$. Now $nx-w\in j(L)$, so
$n[x]=[nx-w]$ is torsion by the norm calculation. Multiplying $n$ by a
nonzero annihilator of this last class proves that $[x]$ is torsion.
This is the argument of `torsion_of_projection`.

The factorization formula of `TorusFundamentalStatement` applied to
$1_T$ identifies $p(x)$ with the image of `torusToFundamental` on $x$
under $\pi_1(i)$. On torsion coinvariants, $c=[x]$ therefore satisfies
$i_*(\mathrm{torusToReductive}(c))=b$. This proves `EllipticProjection`
over any field with the given separable closure.

## Local realization

For a quasi-split group over a nonarchimedean local field,
`LocalEllipticTorusStatement` supplies the elliptic choice. Apply the lift
above to $b$. By `TorusDualityStatement` there is a normalized isomorphism
$d:H^1(F,T)\simeq (M_\Gamma)_{\rm tors}$. Choose $z$ with $d(z)=c$.
The normalization clause of `ReductiveInvariant` gives $z$ the invariant
`torusToReductive` of $c$. Its naturality clause for $i$ then gives
`schemeH1Map F K a.inclusion` of $z$ the invariant $b$, as required by
`ReductiveSurjectivity`.
