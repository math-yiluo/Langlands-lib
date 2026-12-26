# Lifting archimedean two-term classes through a splitting layer

`ArchimedeanWeil.lift` proves `ArchimedeanWeil.Statement`, a simultaneous
version of the archimedean extension of $\delta_0$ in Mœglin–Waldspurger,
vol. II, X.9, p. 1253.

Use the defining property of the local Weil map at the prescribed layer
$E/F$ to choose an embedding $\psi$ of $E$ extending $\varphi$ and an element
$x$ of the relative Weil group such that the local map, conjugated by $x$,
is a local-to-relative Weil map at $\psi$.

In the complex case (`complexCase`), degree one makes the Galois group
trivial, so the projection of every local element is trivial and the
action of the Galois group on idèle classes is the identity. The place of
$E$ defined by $\psi$ is complex, because the restriction of $\psi$ to $F$
is nonreal. The first part of `ArchimedeanRetraction.retract` gives a
continuous retraction of the complex single-place map at this place, and
`kernel` from `ArchimedeanWeilKernel` corrects its coordinates to those of
the local Weil map. The required conjugation relation
$b\,r(a)\,b^{-1}=r(a)$ holds by commutativity of $\mathbb C^\times$.

In the real case (`realCase`), $\psi$ is nonreal above the real embedding
$\varphi$, so the place of $E$ it defines ramifies over $F$. The image
$\sigma$ of the standard element $j\in W_{\mathbb R}$ in the Galois group is
not the identity, since it induces complex conjugation through $\psi$; as
the Galois group has order two, $\sigma$ generates it and the projection is
surjective on the local group. The complex component $\mathbb C^\times$ of
$W_{\mathbb R}$ projects trivially. Every local element has the form $z$ or
$zj$ with $z\in\mathbb C^\times$ (`components`), and only the former can
equal the image of an idèle class, since $zj$ projects to $\sigma$. The
second part of `ArchimedeanRetraction.retract`, applied with $\sigma$, gives
a retraction $R$ with $R(\sigma a)=\overline{R(a)}$, and `kernel` corrects
its coordinates while keeping this relation. On elements $zj$ the relation
$jzj^{-1}=\bar z$ gives the required conjugation relation, and on elements
$z$ commutativity of $\mathbb C^\times$ gives it.

In both cases `relative` from `ArchimedeanWeilGlue` yields a retraction of
the relative Weil group compatible with the projection to the Galois group.
`absolute` then gives the retraction of the absolute Weil group required by
`Splits` and surjectivity of localization on continuous two-term classes.
