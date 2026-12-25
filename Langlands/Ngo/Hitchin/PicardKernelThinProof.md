# Proof that the stack kernel on a geometric curve is thin

This module proves `Langlands.Ngo.Hitchin.PicardKernelThinStatement` from
`Langlands.Ngo.Hitchin.PicardKernelThin` as the theorem
`Langlands.Ngo.Hitchin.picardKernelThin`. The statement is the property of
the kernel $R_a$ of $P_a\to P_a^\flat$ that Ngô Bảo Châu, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §4.9.1,
p. 69, needs to treat $R_a$ as a scheme: its groupoid fibres have no
nontrivial automorphisms. The proof uses schematic density in place of
reducedness, because the total space of a torsor over a nonreduced test
scheme $T$ may itself be nonreduced. It does not use smoothness of $J$.

## A cancellation lemma

`PicardKernelThin.eq_of_comp_eq`. Let $Y$ be a scheme and $V\subseteq Y$ an
open with $V\hookrightarrow Y$ quasi-compact and schematically dominant. Let
$j:A\to B$ be a map of $Y$-schemes with $A$ separated over $Y$, such that the
base change $j_V$ is a monomorphism over $V$. If $W$ is flat over $Y$ and
$u,v:W\to A$ satisfy $u\circ j=v\circ j$, then $u=v$.

Proof in Lean: let $W_V=W\times_Y V$ with first projection $c:W_V\to W$.
Under the adjunction `Over.mapPullbackAdj` between composition with
$V\hookrightarrow Y$ and pullback to $V$, the maps $c\circ u$ and $c\circ v$
correspond to maps $W_V\to A_V$. Composed with $j_V$ these become the
transposes of $c\circ u\circ j=c\circ v\circ j$ (naturality of the
adjunction), so they are equal and, $j_V$ being mono, $c\circ u=c\circ v$.
The projection $c$ is schematically dominant by Mathlib's
`IsSchemeTheoreticallyDominant.pullbackFst`, the flat base change of the
quasi-compact schematically dominant $V\hookrightarrow Y$ (Stacks Project,
Tag 081H). The Library's `SchematicHomEquality.over_hom_ext` then gives
$u=v$, since maps into a separated $Y$-scheme are determined on a
schematically dominant source. This last step holds for nonreduced $W$.

## Thinness over a flat family

`PicardKernelThin.thin_of_flat`. Let $X$ be a scheme over $B$, and let
$j:J\to H$ be a map of commutative group schemes on $X$ with $J$ separated.
Suppose $j$ restricted to an open $V$ of $X$ is a monomorphism, and that
$V\hookrightarrow X$ is quasi-compact and schematically dominant. Then for every
$T$ over $B$ such that $X_T\to X$ is flat, any two objects $R,R'$ of
`picardKernelFiber X j T` have at most one arrow $R\to R'$.

Proof in Lean: let $f,g:R\to R'$, with underlying isomorphisms of torsors
$f_e,g_e:P\to P'$. By simple transitivity of $P'$, evaluated on the test
scheme $W=P$ (`FppfTorsor.simplyTransitive`), there is a point $c$ of
$J_{X_T}$ over $W$ with $c\cdot f_e=g_e$. Both arrows commute with the
equivariant maps $a,a'$ to $H_{X_T}$, so equivariance of $a'$ gives
$c\cdot a=a$. Transport along `Over.mapPullbackAdj` to points over $X$
(`FppfTorsor.TwistBaseChange.point_smul`, and `kernelAction_apply` for the
action through $j$) turns this into $(c'\circ j)\cdot\alpha=\alpha$ in the
group of points of $H$ over $W$ regarded as an $X$-scheme. Here
$c'=$`baseChangePointsEquiv`$(c)$ and $\alpha$ is the transpose of $a$.
Hence $c'\circ j=1=1\circ j$. The $X$-scheme $W$ is flat over $X$, as the
composite of the flat torsor $W\to X_T$ and the flat $X_T\to X$. The
cancellation lemma therefore gives $c'=1$. Since `baseChangePointsEquiv` is
a multiplicative equivalence, $c=1$, so $g_e=f_e$ and $f=g$
(`QuotientObject.Hom.ext`, `FppfTorsor.Hom.ext`, `Iso.ext`).

## Density of the open on the geometric curve

`PicardKernelThin.dense_of_marks`. Keep the hypotheses of the statement: $X$
is smooth of relative dimension one over $k$, $\Omega$ is algebraically
closed, $X_\Omega$ is `family X (Over.mk t)`, and the marks `mark X x`, for
$x$ in the finite set $S$, are exactly the points
$x:\operatorname{Spec}\Omega\to X$ whose point of $X_\Omega$ lies outside
$V$. Then $V$ is dense in $X_\Omega$.

Proof in Lean: the projection $p:X_\Omega\to\operatorname{Spec}\Omega$ is
smooth of relative dimension one by base change, so $X_\Omega$ is a Jacobson
space (`LocallyOfFiniteType.jacobsonSpace`). Each mark is a section of $p$,
hence a closed point (`pointEquivClosedPoint`). So the union $M$ of the finitely
many marks is closed. Every closed point $z\notin V$ lies in $M$. Indeed
`pointOfClosedPoint` gives a section $\sigma$ of $p$ through $z$. Its
composite with the projection to $X$ is a point $x$ over $t$, and
`mark X x`$=\sigma$ by the universal property of the pullback, so $x\in S$.
Since $X_\Omega$ is Jacobson, the closed set $X_\Omega\setminus V$ is the
closure of its closed points, so it is contained in $M$. If a nonempty open $U$
missed $V$, it would be contained in $M$ and consist of closed points. A point
$z\in U$ has coheight one, by the WeilConjectures lemma
`coheight_eq_of_smoothOfRelativeDimension_of_isClosed`, so it has a proper
generization $y$. Then $y\in U$ since $U$ is open, $y$ is closed, and
$z\in\overline{\{y\}}=\{y\}$, a contradiction.

## The theorem

`picardKernelThin`. Apply `thin_of_flat` to $X_\Omega$ over
$\operatorname{Spec}\Omega$ and the open $V$:

- $X_\Omega$ is reduced (`isReduced_of_smooth` from the WeilConjectures
  library) and locally noetherian, being of finite type over a field, so
  $V\hookrightarrow X_\Omega$ is quasi-compact.
- $V$ is dense by `dense_of_marks`, so $V\hookrightarrow X_\Omega$ is
  dominant and, $X_\Omega$ being reduced, schematically dominant
  (`IsSchemeTheoreticallyDominant.of_isDominant`).
- $J$ is affine, hence separated, over $X_\Omega$.
- The base change of $j$ to $V$ is an isomorphism of commutative group
  schemes. Its underlying map of $V$-schemes is the pullback of $j$, which
  therefore has a retraction and is a monomorphism.
- For $T$ over $\Omega$, the map $X_{\Omega,T}\to X_\Omega$ is the base
  change of $T\to\operatorname{Spec}\Omega$, which is flat because the target
  is the spectrum of a field.
