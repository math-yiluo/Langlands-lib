# Proof of the rational Lie parameter of a centralizer diagram

`Langlands.Endoscopy.Weighted.diagramLieParameter` proves
[`DiagramLieParameterStatement`](DiagramLieParameter.md), the passage from a
rational regular Lie element of the first centralizer to a stable class on the
barred endoscopic group and a central element of the barred ambient group in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3, p. 151.
The module first proves the conditional form
`DiagramLieParameterProof.diagramLieParameter_of`, which derives the statement
from [`DiagramCartanStatement`](DiagramCartan.md) and
[`DiagramLieCoverStatement`](DiagramLieCover.md), and then applies it to
`diagramCartan` from `Langlands.Endoscopy.Weighted.DiagramCartanProof` and
`diagramLieCover` from `Langlands.Endoscopy.Weighted.DiagramLieCoverProof`.
The other inputs are the proved theorems `diagramIsogeny`
([`DiagramIsogenyStatement`](DiagramIsogeny.md)), `diagramCenters`
([`DiagramCentersStatement`](DiagramCenters.md)), `diagramActions`
([`DiagramActionsStatement`](DiagramActions.md)) and
`stableToralClassRational` ([`StableToralClassStatement`](StableToralClass.md)),
together with the lemmas `orbit_eq_of_mem`, `mem_of_orbit_eq` and
`fixed_of_mem` of `StableToralClassProof` and `pig_bijective` and
`second_bijective` of `DiagramCentersProof`.

Notation: $m,a,h,b,g$ are the vertices of a `DiagramLieData` $L$, with based
data $D'=$ `m.datum`, $A=$ `a.datum`, $B=$ `b.datum`, $H=$ `h.datum`,
$G=$ `g.datum`; $\Gamma=\mathrm{Gal}(K/F)$. For a vector $x\in K\otimes A^\vee$
write $A(x)$ for `diagramToralPoint A K x`, similarly $B(u)$, and $c_d(y)$ for the
central vector `diagramCentralVector` of a point $y$ of the connected centre of
a vertex $d$. $\mathcal O(X)$ is the full Weyl orbit `toralOrbit Set.univ X`, and
$\mathrm{St}_d(X)$ is the rational locus `stableToralClass` on the vertex $d$.

## Galois action on coefficients

For $\sigma\in\Gamma$ and a lattice $M$, `gal σ M` is $\sigma\otimes 1$ on
$K\otimes_{\mathbb Z}M$; `baseChange_gal` shows that it commutes with the scalar
extension of every integral linear map. For an automorphism $\alpha$ of a root
datum, `changePoint_diagramToralPoint` computes the point obtained from the
toral point of $x$ by the weight map of $\alpha$ and by $\sigma$ on values: it is
the toral point of $(\sigma\otimes1)\bigl((\alpha^\vee)^{-1}_K x\bigr)$, where
$\alpha^\vee$ is the coweight map. The proof is tensor induction on $x$, using
$\langle\alpha\chi,\alpha^\vee y\rangle=\langle\chi,y\rangle$
(`toLinearMap_weightEquiv`) and that $\sigma$ fixes integers.
`changePoint_centralPoint` is the same computation for points of the connected
centre, with the action `diagramCenterAction` of $\alpha$ on the centre.

## Weyl orbits and Galois-fixed orbits

`changePoint_weylPoint` shows that the change by a weight map $\alpha$ turns
the Weyl translate by $w$ into the Weyl translate by $\alpha w\alpha^{-1}$, and
`conj_mem_leviWeyl` that conjugation by the weight map of an automorphism
preserves the Weyl group: it sends the reflection in $i$ to the reflection in
`indexEquiv i`, and the general case is induction on the closure. Hence
`orbit_changePoint`: such a change preserves equality of Weyl orbits. Since
the orbit of $X$ is mapped onto the orbit of its change,
`isFixedToralClass_iff` shows that $X$ satisfies `IsFixedToralClass` exactly when,
for every $\sigma$, the change of $X$ by the star action of $\sigma$ and by
$\sigma$ on values lies in $\mathcal O(X)$. Finally
`stableToralClass_eq_of_orbit` shows by `mem_of_orbit_eq` in both directions
that $\mathrm{St}_d(X)$ depends only on $\mathcal O(X)$.

## The splitting

`secondToFirst C` is the scalar extension of the composite $\pi\circ g$ of the
diagram applied to the second coordinates `diagramSecondCoordinates`. Over a
field of characteristic zero it is injective (`secondToFirst_injective`,
from `pig_bijective` and `second_bijective`), and a splitting $(s,z)$
(`IsDiagramSplitting`) says exactly that it sends $(s(x),z(y))$ to the first
coordinates of $(x,y)$. Therefore `splitting_unique`: two splittings agree,
by evaluating at $y=0$ and at $x=0$. Since `secondToFirst` and
`diagramFirstCoordinates` are scalar extensions of integral maps, they commute
with $\sigma\otimes1$, and injectivity gives `splitting_gal`:
$s(\sigma x)=\sigma s(x)$ and $z(\sigma y)=(\sigma z(y)_1,\sigma z(y)_2)$.

## Coordinates of the points

`sourcePoint_eq` and `barredPoint_eq` rewrite the source point of $(x,y)$ and the
barred point of $(u,v)$ as the points `diagramLiePoint` of the first cover
$a\to m$ (with the integral map $e_1$) and of the second cover $b\to h$ (with
$h^{-1}\circ e_2$), the form in which `DiagramLieCoverStatement` is stated;
`diagramLiePoint_zero` is the case $x=0$. `starHom d` is the star action of
$\Gamma$ on the vertex $d$ as a homomorphism into the automorphisms of its root
datum, and `starHom_simple` shows that it preserves the simple indices; these are
the hypotheses of `DiagramActionsStatement`.

## Consequences of the two inputs

In the section `Assembly` the two statements are hypotheses `hC` and `hL`, the
field $F$ has characteristic zero, $K$ is an algebraic closure of $F$, and
$K$ has characteristic zero. Applied to the first cover (`L.firstCover`,
`L.first`), `DiagramLieCoverStatement` gives `source_surj` (every toral point of
$m$ has source coordinates, from bijectivity of `diagramLiePoint`),
`source_regular_iff` (the source point of $(x,y)$ is regular iff $A(x)$ is),
`source_orbit` ($\mathcal O$ of the source points of $(x,y)$ and $(x',y')$
agree iff $\mathcal O(A(x))=\mathcal O(A(x'))$ and $y=y'$), `source_fixed_iff`
(the source point is Galois-fixed iff $A(x)$ and $c_m(y)$ are) and
`source_class` (for a rational central element $Z$ of coordinate $y$, the
rational locus of the source point is the image of $\mathrm{St}_a(A(x))$ under
$V\mapsto df_1(V)+Z$). Applied to the second cover it gives
`barred_regular_iff`, `barred_orbit` and `barred_class` in the same way.
`center_eq_of_orbit` is the orbit clause at $x=x'=0$: central vectors of $m$
with the same Weyl orbit have equal coordinates.

`DiagramCartanStatement`, applied with an isogeny from `diagramIsogeny`, gives
`cartan_regular` ($A(x)$ is regular iff $B(s(x))$ is) and `cartan_orbit`
($\mathcal O(A(x))=\mathcal O(A(x'))$ iff $\mathcal O(B(s(x)))=\mathcal O(B(s(x')))$).

## Galois-fixed orbits on the barred side

`central_fixed`: if $c_m(y)$ is Galois-fixed, so are $c_h(z(y)_1)$ and
$c_g(z(y)_2)$. By `isFixedToralClass_iff` and `changePoint_centralPoint`, for
each $\sigma$ the central vector of $\sigma\otimes1$ applied to the centre
action of the star automorphism of $\sigma$ on $y$ has the orbit of $c_m(y)$, so
that vector of the centre equals $y$ by `center_eq_of_orbit`. The central part
of `diagramActions`, applied with the star actions of the five vertices and
`L.transport`, says that $z$ intertwines the centre actions on $m$ with those on
$h$ and $g$; with `splitting_gal` this gives the same invariance of $z(y)_1$
and $z(y)_2$, and `changePoint_centralPoint` with `isFixedToralClass_iff` turns
it back into Galois-fixedness.

`semisimple_fixed`: if $A(x)$ is Galois-fixed, so is $B(s(x))$. For each
$\sigma$, `changePoint_diagramToralPoint` writes the change of $A(x)$ as
$A(\sigma(\alpha^\vee_\sigma)^{-1}x)$, whose orbit is $\mathcal O(A(x))$;
`cartan_orbit` transports this to $b$, and `splitting_gal` with the semisimple
part of `diagramActions` rewrites $s(\sigma(\alpha^\vee_\sigma)^{-1}x)$ as
$\sigma(\beta^\vee_\sigma)^{-1}s(x)$, which is the change of $B(s(x))$.

## The parameter

`param_spec`: if $q$ satisfies `IsParameter` for $Y$, then for every splitting
$(s,z)$ and all $(x,y)$ whose source point is a point $X$ with
$Y\in\mathrm{St}_m(X)$, one has $q_1=\mathrm{St}_h(\text{barred point of }
(s(x),z(y)_1))$ and $q_2$ is central (`IsDiagramCentralLie`) with coordinate
$z(y)_2$. The witnesses $(s',z',x',y')$ of $q$ satisfy $s'=s$, $z'=z$ by
`splitting_unique`. Since $Y$ lies in the rational loci of both source points,
their orbits agree (`orbit_eq_of_mem`), so `source_orbit` gives
$\mathcal O(A(x'))=\mathcal O(A(x))$ and $y'=y$; then `cartan_orbit`,
`barred_orbit` and `stableToralClass_eq_of_orbit` identify the two rational
loci on $h$.

`realizes` proves `Realizes` for any parameter, any diagram isogeny, any
splitting and any source coordinates of a regular $X$ with
$Y\in\mathrm{St}_m(X)$, when $b$ is quasi-split. $B(s(x))$ is regular by
`source_regular_iff` and `cartan_regular`, so the barred point is regular by
`barred_regular_iff`. The source point is Galois-fixed (`fixed_of_mem`), so
$A(x)$ and $c_m(y)$ are (`source_fixed_iff`), hence $B(s(x))$
(`semisimple_fixed`) and $c_h(z(y)_1)$ (`central_fixed`) are. The first clause
of `DiagramLieCoverStatement` gives the rational central elements $Y_Z$ on $m$
and $\bar Y_Z$ on $h$; the quasi-split clause of `stableToralClassRational`
gives $\bar Y_{\rm SC}\in\mathrm{St}_b(B(s(x)))$; `source_class` writes
$Y=df_1(Y_{\rm SC})+Y_Z$ with $Y_{\rm SC}\in\mathrm{St}_a(A(x))$.
`DiagramCartanStatement` supplies the toral units and the transport formula
for $B(s(x))$, and `param_spec` with `barred_class` gives
$df_2(\bar Y_{\rm SC})+\bar Y_Z\in q_1$.

`diagramLieParameter_of` assembles the statement. $K$ has characteristic zero
because $F\to K$ is injective. `diagramIsogeny` gives a diagram isogeny and
`diagramCenters` a splitting $(s,z)$. For a regular $X$ and
$Y\in\mathrm{St}_m(X)$, `source_surj` gives coordinates $(x,y)$ of $X$; as above
$c_m(y)$ and then $c_g(z(y)_2)$ are Galois-fixed, so the first clause of
`DiagramLieCoverStatement` gives a unique rational central $Z$ on $g$ with
coordinate $z(y)_2$. The pair of $\mathrm{St}_h$ of the barred point of
$(s(x),z(y)_1)$ and $Z$ is a parameter, witnessed by $(s,z,x,y)$, and
`param_spec` with the uniqueness of $Z$ shows that every parameter equals it.
For any parameter $q$: $q_1$ is nonempty by the last clause of `realizes`;
an element $Y'$ conjugate to $Y$ over $K$ lies in $\mathrm{St}_m(X)$ by the
conjugacy clause of `stableToralClassRational`, so the same witnesses make $q$
a parameter of $Y'$; $(x,y)$ are source coordinates of $X$; and `realizes`
gives the decompositions.
