# Closed rational Lie orbits with maximal torus centralizer

`RationalLie.torusCentralizerClosed` proves
[`TorusCentralizerClosedStatement`](TorusCentralizerClosed.md). Let $G$ be
an affine connected reductive group locally of finite type over a
nonarchimedean local field $F$ of either characteristic. If the full
scheme centralizer of $x\in\operatorname{Lie}(G)(F)$ is represented by a
maximal torus, then $G(F)x$ is closed in the module topology. No separate
condition on a discriminant is needed.

The main step works for any action of $G$ on an affine $F$-scheme $X$
locally of finite type. Let $v\in X(F)$ have a maximal torus as its full
stabilizer. The torus fixes $v$ on all tests, so
[`TorusFixedOrbit.isClosed_geometricOrbit`](ToralOrbitDescent.md) gives
closedness in $X(F)$ of the set of points conjugate to $v$ over $\bar F$.
Consequently every point $y$ in the closure of $G(F)v$ lies in this set.
To show that $y\in G(F)v$, we study the orbit map through **$y$**.

## Lifting in an orbit fibre

Write $m_y(g)=g y$, $A=F[G]$, $C=F[X]$, $\varphi=m_y^*\colon C\to A$
and $B=\operatorname{im}\varphi$. The argument for rational openness in
[`RationalClassOpen`](../SimultaneousTransfer/RationalClassOpen.md) uses
generic smoothness in characteristic zero. Here we obtain a smooth
localization of $A$ over $B$ by lifting points in the fibres of $m_y$.

`lift_orbit_fibre` uses a smooth affine group $H$ with a homomorphism
$j\colon H\to G$ whose image on every test is the stabilizer of $v$.
Let $D$ be an $F$-algebra, let $I\subseteq D$ satisfy $I^2=0$, and write
bars for reduction modulo $I$. Suppose $w\in G(D)$ carries $v$ to $y$.
Given $g\in G(D)$ and $p\in G(D/I)$ with $p y=\bar g y$, we have
\[
 (\overline{g w})^{-1} p\bar w\in\operatorname{Stab}(v)(D/I).
\]
Choose $t\in H(D/I)$ mapping to this element. Smoothness of $H$ gives
formal smoothness of its coordinate algebra, so $t$ lifts to $s\in H(D)$.
Then
\[
 q=g w j(s) w^{-1}\qquad\text{satisfies}\qquad \bar q=p,\quad q y=g y.
\]
This uses the stabilizer equality over both test rings, including their
infinitesimal structure.

In `smooth_away_orbitMap`, geometric conjugacy supplies $w$ over $\bar F$,
which suffices for any $D$ equipped with an $F$-algebra map $\bar F\to D$.
The equivalences `affineSchemePointEquiv` commute with composition and
change of coefficients. Thus $p y=\bar g y$ says that the corresponding
maps $A\to D/I$ agree on $\varphi(C)$, and the lift $q$ agrees with $g$
on $\varphi(C)$ before reduction.

## From fibre lifts to a smooth localization

`exists_smooth_away_of_fibre_lifts` applies to a map $\varphi$ of finitely
generated $F$-algebras with $A$ a domain. In the orbit application,
integrality follows from smoothness and connectedness of $G$ by
`CharacterLatticeProof.isIntegral_of_smooth`. Since $B$ is a quotient of
$C$, it is noetherian, and $A$ is finitely presented over $B$.

Embed $A$ in $K=\overline{\operatorname{Frac}(A)}$. To show that
$K\otimes_B A$ is smooth over $K$, use the square-zero lifting criterion
`Algebra.FormallySmooth.of_comp_surjective` and finite presentation. For
a $K$-algebra $D$ with square-zero ideal $I$, a $K$-map from the tensor
product to $D/I$ corresponds by `AlgHom.liftEquiv` to a $B$-map
$p\colon A\to D/I$. Let $g$ be the composite $A\to K\to D$. The maps
$p$ and $\bar g$ agree on $B$ by construction. Choose an $F$-embedding
$\bar F\to K$ and apply the fibre lift above. The lifted $q$ agrees with
$g$ on $B$, so it corresponds to the required $K$-map into $D$.

`exists_smooth_away_of_smooth_generic` descends this smoothness to
$S=L\otimes_B A$ over $L=\operatorname{Frac}(B)$ using
`Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat` for $L\to K$.
Since $L$ is a localization of $B$, $S$ is formally smooth over $B$.
The pushout description identifies $S$ as the localization of $A$ at
the images of nonzero elements of $B$. These remain nonzero in $A$, so
$A_{(0)}$ is a further localization and is formally smooth over $B$.
`Algebra.IsSmoothAt.exists_notMem_smooth` now gives $f\ne 0$ in $A$ with
$A[1/f]$ smooth over $B$.

## The open set and the limit point

`HasOrbitPatch` records the part of the rational openness argument needed
at $y$. In affine coordinates it asks for $f\ne 0$ and an open set $V$ of
$F$-points of $C$ with
\[
 V\cap Z(\ker\varphi)=
 \{p\circ\varphi\mid p\colon A\to F\text{ an }F\text{-algebra map},\ p(f)\ne 0\}.
\]
`HasOrbitPatch.of_smooth_away` follows the open mapping step of
`SimultaneousTransfer.exists_isOpen_inter_eq_image`. Smoothness makes the
image of the points of $A[1/f]$ open in the points of $B$ by
`isOpenMap_precomp_of_smooth_localField`. The surjection $C\to B$ embeds
the latter space in the points of $C$ with image $Z(\ker\varphi)$. The
points of $A$ extending to $A[1/f]$ are exactly those nonzero on $f$.

In `mem_range_of_orbit_patch`, rational density gives $b\in G(F)$ with
$f(b)\ne 0$ by `SimultaneousTransfer.exists_eval_ne_zero`. Thus $b y\in V$.
Continuity of translation by $b$ and the closure hypothesis give $g\in G(F)$
with $b g v\in V$. This point is geometrically conjugate to $y$, hence
annihilates $\ker\varphi$ by
[`TorusFixedOrbit.eval_eq_zero_of_mem_geometricOrbit`](ToralOrbitRational.md).
The displayed identity yields $k\in G(F)$ with $k y=b g v$. Therefore
$y=k^{-1} b g v$. The theorem `isClosed_range_of_torus_stabilizer` combines
these steps, using smoothness of the torus and affineness from its closed
immersion into $G$.

## Lie coordinates

Finally `torusCentralizerClosed` uses the finite coordinates of the
adjoint representation. The equality
`Lie.elementCentralizer_eq_adjointRepresentation_stabilizer` identifies
the given centralizer with the stabilizer of `liePoint G x` in the
coefficient space. By [`act_liePoint` and `liePoint_injective`](ToralOrbitClosedProof.md),
the rational Lie orbit is the preimage of the closed rational orbit in
that space. The linear coordinate map is continuous for the module topology,
and `continuous_constantCoefficientPoint` gives continuity from coordinates
to rational points. Taking the preimage proves the assertion.
