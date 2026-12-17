# Equivariant approximation over a complete DVR: proof

`Langlands.AlgebraicGeometry.DvrEquivariantApproximation.dvrEquivariantApproximation.{u}`
proves exactly `Langlands.AlgebraicGeometry.DvrEquivariantApproximationStatement.{u}`,
stated in the module `Langlands.AlgebraicGeometry.DvrEquivariantApproximation`, for an
arbitrary universe parameter `u`. It applies `of_lifting` to two Library theorems:
`Langlands.AlgebraicGeometry.dvrFiniteFlatLifting`, which proves
`DvrFiniteFlatLiftingStatement`, and
`Langlands.AlgebraicGeometry.LocalFiniteFlatIso.localFiniteFlatIso`, which proves
`LocalFiniteFlatIsoStatement`. The theorem `of_lifting` derives the approximation
statement from these two statements taken as hypotheses. The argument is the one
outlined in the statement's Markdown page.

## Notation

Let $R$ be a complete discrete valuation ring with maximal ideal $I$, and write
$S=\operatorname{Spec}R$. "Over level $j$" means that a map to $S$ factors through
$\operatorname{Spec}(R/I^{j+1})$, which is what `FactorsModPow I j` says. For a
parameter $u:B\to C$ write $T_u=B\times_{u,C,\pi}T$, with projections
$\mathrm{pr}_B$ and $\mathrm{pr}_T$. A map into $T_u$ is determined by its two
coordinates. Put $X=T_a$, a scheme over $S$ through $\mathrm{pr}_S$, and for the data
$b:B\to S$ and $a':B\to C$ put $Y=T_{a'}$ with structure map
$q=b\circ\mathrm{pr}_B:Y\to S$. Both $X\to S$ and $q$ are finite and flat, as base
changes and composites of finite flat maps (Mathlib's instances for `IsFinite` and
`Flat`).

## Step 1: the bound

Given $m$, `DvrFiniteFlatLiftingStatement` applied to $X\to S$ gives $n$ and $N$ with
$m\le n<N$. The hypotheses it needs are the finiteness and flatness of $X\to S$ and the
étaleness of its generic fibre, which is a hypothesis of the statement. The theorem
uses this $N$, so $m<N$. The numbers $n$ and $N$ depend only on $X$ and $m$, and both
uses of the lifting statement below, for $Y$ and for $W\times_S Y$, use them.

## Step 2: lifting the canonical comparison

Fix $b$ and $a'$ as in the statement. A map that factors through a thickening factors
through every larger one (`factorsModPow_mono`, by induction with
`AdicAffinePoints.transition`). Let $Y_N$ be the base change of $Y$ to
$\operatorname{Spec}(R/I^{N+1})$, with projection $y_N:Y_N\to Y$. The structure map of
$\mathrm{pr}_B\circ y_N$ factors through level $N$, so the hypothesis on $a'$ gives
$a'\circ\mathrm{pr}_B\circ y_N=a\circ b\circ\mathrm{pr}_B\circ y_N$. Hence
`canonicalMap` $Y_N\to X$, with coordinates $q\circ y_N$ and
$\mathrm{pr}_T\circ y_N$, is defined. It lies over $S$, and the existence part of the
lifting statement gives $g:Y\to X$ over $S$ that agrees with `canonicalMap` on every
test over level $n$.

`snd_of_agree` turns this into the property used below. For every point
$y:Z\to Y$ with $q\circ y$ over level $n$, one has
$\mathrm{pr}_T\circ g\circ y=\mathrm{pr}_T\circ y$. Indeed $q\circ y$ is also over level
$N$, so $y$ factors through $Y_N$, and the agreement with `canonicalMap` gives the
equation.

## Step 3: the comparison and its invertibility

Since $\mathrm{pr}_S\circ g=q=b\circ\mathrm{pr}_B$, the coordinates $\mathrm{pr}_B$
and $\mathrm{pr}_T\circ g$ define `comparison g hg` $:T_{a'}\to T_{b\circ a}$, a map
over $B$.

`isIso_comparison` applies `LocalFiniteFlatIsoStatement` over the Noetherian local
ring $R$ to this map, with structure maps $b\circ\mathrm{pr}_B$ on both sides. It must
show that each point $x:Z\to T_{b\circ a}$ over level $0$ has exactly one preimage.
The base map of $x$ is over level $0$, hence over level $N$, so $a'$ and $a\circ b$
agree on $\mathrm{pr}_B\circ x$. The coordinates of $x$ therefore define a point
$y:Z\to T_{a'}$, and Step 2 at level $0\le n$ gives $\mathrm{comparison}\circ y=x$. If
also $\mathrm{comparison}\circ y'=x$, then $y'$ has the $B$-coordinate of $x$. Its base
map is then over level $0$, and Step 2 shows that its $T$-coordinate is that of $x$.
Thus $y'=y$, and the comparison is an isomorphism. Let $e$ be this isomorphism
(`asIso`).

## Step 4: equivariance

`intertwines_comparison` proves `IntertwinesFiberAction` for the comparison. Let
$V=W\times_S Y$, the pullback of $w$ and $q$. It is finite and flat over $S$ through
$v=q\circ\mathrm{pr}_Y$. Since $\pi\circ\mathrm{pr}_T=a'\circ\mathrm{pr}_B$ on $Y$ and
$c\circ a'=b$, the operation `actOnFiber` is defined on the pair
$(\mathrm{pr}_W,\mathrm{pr}_Y)$. Since $c\circ a$ is the identity, it is also defined
on $(\mathrm{pr}_W,g\circ\mathrm{pr}_Y)$ as an operation on $X=T_a$. This gives two
maps $V\to X$ over $S$:
$G_1=g\circ\mathrm{act}(\mathrm{pr}_W,\mathrm{pr}_Y)$ and
$G_2=\mathrm{act}(\mathrm{pr}_W,g\circ\mathrm{pr}_Y)$.

Let $z:Z\to V$ be a test with $v\circ z$ over level $n$. Naturality of the operation
(`comp_actOnFiber`) moves $z$ inside. Step 2, applied to the points
$\mathrm{act}(\mathrm{pr}_W z,\mathrm{pr}_Y z)$ and $\mathrm{pr}_Y z$ of $Y$, shows
that $G_1\circ z$ and $G_2\circ z$ both have $T$-coordinate
$\mu(\mathrm{pr}_W z,\mathrm{pr}_T\mathrm{pr}_Y z)$. Both have $S$-coordinate
$v\circ z$. The uniqueness part of the lifting statement for $V$ then gives $G_1=G_2$
(`eq_of_lifting`, used with $G_1$ restricted to the $N$-th thickening of $V$ as the
map to be lifted).

Now let $g_0:Z\to W$ and $x:Z\to T_{a'}$ be such that the operation is defined. The
pair defines a map $Z\to V$, and precomposing $G_1=G_2$ with it gives
$g\circ\mathrm{act}(g_0,x)=\mathrm{act}(g_0,g\circ x)$. Taking $T$-coordinates
(`comparison_snd`, `actOnFiber_snd`) gives the $T$-coordinate of the required
identity. The $B$-coordinates agree because the comparison is over $B$
(`comparison_fst`, `actOnFiber_fst`).

## Step 5: canonical reduction

Let $j\le m$ and let $x:Z\to T_{a'}$ have base map over level $j$. Then it is over
level $n$, and Step 2 gives
$\mathrm{pr}_T\circ e\circ x=\mathrm{pr}_T\circ g\circ x=\mathrm{pr}_T\circ x$.
Together with Steps 3 and 4 this is `IsAdicCoverIso` at index $m$ for $e$.

## Step 6: further restriction

For any $r:D\to B$ and any morphism $\varphi:T_{a_1}\to T_{a_2}$ over $B$,
`baseChangeHom` is the morphism $T_{r\circ a_1}\to T_{r\circ a_2}$ over $D$ with
coordinates $\mathrm{pr}_D$ and $\mathrm{pr}_T\circ\varphi\circ\rho_1$. Here $\rho_i$
is `restrictCover` for the parameter $a_i$, whose coordinates are given by
`restrictCover_fst` and `restrictCover_snd`. `baseChangeHom_restrictCover` shows
$\rho_2\circ\varphi_D=\varphi\circ\rho_1$, which is the required compatibility.
`baseChangeIso` gives the base change of an isomorphism over $B$, with the base change
of the inverse as its inverse.

`intertwines_baseChangeHom` shows that equivariance passes to the base change, since
the operation commutes with $\rho_1$ (`actOnFiber_restrictCover`).
`isAdicCoverIso_baseChangeIso` shows that all of `IsAdicCoverIso` passes to the base
change, with $r\circ b$ as base map. A point $x$ of $T_{r\circ a_1}$ and the point
$\rho_1\circ x$ of $T_{a_1}$ have the same base map in $S$ and the same
$T$-coordinate. Applied to $e$, this gives the isomorphism required for every $D$ and
$r$. No hypothesis on $r$ is used.

## Use of the hypotheses

The completeness of $R$, the fraction field $K$ and the generic étaleness of $X$ enter
only through `DvrFiniteFlatLiftingStatement`. That $R$ is local and Noetherian enters
only through `LocalFiniteFlatIsoStatement`. The finiteness and flatness of $w$ make $V$
finite and flat over $S$. The finiteness and flatness of $\pi$ and $b$ make $X$, $Y$
and $T_{b\circ a}$ finite and flat over $S$. No group structure on $W$ and no
property of $\mu$ beyond `hμ` is used.

## Origin

The statement generalizes the approximation problem in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.5, printed pp. 43–44, around the cartesian diagram and
Lemma 3.5.2 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`), as recorded in
the statement's Markdown page. The proof is a formal deduction from the two input
statements by universal properties of fibre products. The helper declarations of this
module are steps of this argument, not separately attributed results of the source.
