# Proof of the bounded neighborhood criterion

`Langlands.IndSchemePresentation.boundedNeighborhoods` proves
`BoundedNeighborhoodsStatement` from
`Langlands.AlgebraicGeometry.IndSchemePresentation.BoundedNeighborhoods`.
Write $S_n$ for `P.stageRange n`, the image of $X_n(K)$ in $F(K)$, and
give $F(K)$ the final topology `P.geometricTopology`. The proof does not
use the hypothesis that $K$ is algebraically closed.

## Supporting lemmas

`exists_stageInclusion` proves that for $n\le m$ the composite of the
transition maps $X_n\to X_m$ is a closed immersion, and that the points
maps of the two stages agree along it on every affine test. The proof is
by induction on $m$, using the compatibility of the points maps with each
transition map. `stageRange_mono` deduces that $S_n\subseteq S_m$.

`BoundedNeighborhoods.lift_closed` proves that a morphism over a base from
a reduced scheme $Z$ whose image lies in the image of a closed immersion
$i$ factors through $i$. The pullback of $i$ to $Z$ is a closed immersion.
Its image is the preimage of the image of $i$, which is the whole of $Z$,
so it is surjective. A surjective closed
immersion into a reduced scheme is an isomorphism (Mathlib's
`isIso_of_isClosedImmersion_of_surjective`). Its inverse followed by the
second projection is the required factorization.

## The stages are closed

A set is closed in the final topology if its preimage in each $X_m(K)$ is
closed for the topology induced from $X_m$. For $m\le n$ the preimage of
$S_n$ is all of $X_m(K)$, by `stageRange_mono`. For $n\le m$, let $j$ be
the closed immersion $X_n\to X_m$ of `exists_stageInclusion`. The
preimage of $S_n$ is the set of points of $X_m(K)$ that land in the
closed image of $j$. If such a point lands there, then its image lies in
the image of $j$, since $\operatorname{Spec}K$ has a single point. Since
$\operatorname{Spec}K$ is reduced, `lift_closed` factors the point
through $j$, so it comes from $X_n(K)$. Conversely, if a point of
$X_m(K)$ maps to the same element of $F(K)$ as a point $q$ of $X_n(K)$,
then it equals $q$ followed by $j$, by injectivity of the points map of
stage $m$.

## Natural transformations preserve boundedness

Let $\alpha\colon F\to G$ be natural and let $Q$ present $G$. Every point
of $X_n$ lies in an affine open chart $\operatorname{Spec}A\to X_n$. The
chart is itself an element of $F(A)$ through the points map. By
exhaustion of $Q$, its image under $\alpha$ comes from a morphism
$\operatorname{Spec}A\to Y_m$ for some $m$. A rational point of $X_n$
lying in the chart factors through it, as the chart is an open
immersion. By naturality of $\alpha$ and of the two points maps, its
image under $\alpha$ comes from $Y_m(K)$. The stage $X_n$ is quasi-compact
over $\operatorname{Spec}K$ by the finite type hypothesis, hence a
compact space. Finitely many charts therefore cover it. By
`stageRange_mono`, the largest of their indices $m$ is a stage of $Q$
that contains $\alpha(S_n)$.

## Bounded open neighborhoods

Let $(\tau_i)$ be natural automorphisms of $F$ with
`P.IsStageCover τ d`, and put $T_i=\tau_i(S_d)$. Each $T_i$ is closed.
Indeed, the geometric continuity theorem `geometricContinuity`, applied to
$\tau_i$ and to its inverse, makes $\tau_i$ a homeomorphism of $F(K)$,
and $S_d$ is closed.

Every union of the $T_i$ over a set of indices $J$ is closed. Its
preimage in $X_m(K)$ equals the preimage of the union over those
$i\in J$ for which $T_i$ meets $S_m$. These are finitely many indices by
the cover hypothesis, so this smaller union is closed and its preimage
is closed.

Fix $n$ and let $I$ be the finite set of indices with $T_i$ meeting
$S_n$. Let $U$ be the complement of the union of the $T_i$ over
$i\notin I$. Then $U$ is open and contains $S_n$. Every point of $U$
lies in some $T_i$ by the cover hypothesis, necessarily with $i\in I$.
By the previous section applied to $\tau_i$ with $Q=P$, each $T_i$ lies
in some stage $S_{m_i}$. Let $b$ bound the finitely many $m_i$ with
$i\in I$. Then $U\subseteq S_b$ by `stageRange_mono`.
