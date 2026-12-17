# Pointed comparison by étale descent

`Monodromy.comparison` constructs the unique change of group along
$\varphi:D\to E$ carrying $p$ to $q$ when the corresponding monodromies are
$\rho$ and $\varphi\circ\rho$. It uses the right torsor coordinates of
`MonodromyFiber` and works over a connected locally noetherian base.

## Descent from a chart

Let $U\to X$ be surjective étale. For each test scheme $T$, the arrows to $T$
whose domains admit a map to $U$ form a covering sieve, since it contains the
projection $T\times_X U\to T$. The lemmas `local_ext` and `descend` use the
sheaf axiom on this sieve to compare and glue sections.

Suppose $a\in P(U)$ and $b\in Q(U)$ satisfy
$$
  \varphi([g^*a,h^*a])=[g^*b,h^*b]
$$
for every pair $g,h:S\to U$ over $X$, with $\varphi$ applied pointwise.
Given $s\in P(T)$ and $i:S\to T$ with a lift $g:S\to U$, the only possible
local image for a comparison sending $a$ to $b$ is
$$
  g^*b\,\varphi([g^*a,i^*s]).
$$
The coordinate product law and the displayed compatibility give agreement
under further restriction with any new lift. `glueComparison` descends the
formula in $Q$ and checks naturality, equivariance and uniqueness locally.

## From monodromy to compatible transitions

Take the connected component of the product of the two witnessing finite
étale schemes through the pair of chosen lifts. On this common connected
cover $Y$ the restricted sections $a,b$ give $p,q$ at the chosen lift $y$.
Naturality transports both monodromy equations to $Y$. Every lift of $x$ to
$Y$ is of the form $\gamma y$. Thus at two lifts with respective coordinates
$d,e$ relative to $p$, the transition in $P$ is $d^{-1}e$ and the transition
in $Q$ is $\varphi(d^{-1}e)$. By `lc_ext` on $Y\times_X Y$ this equality
holds on the entire overlap. Pullback yields the compatibility for all test
schemes required by `glueComparison`.

The resulting map sends $p$ to $q$ by restriction. Conversely, any pointed
comparison sends $a$ to $b$ on $Y$, since their comparison coordinate is
locally constant on the connected cover and is the identity at $y$.
Uniqueness on the chart therefore proves pointed uniqueness.
