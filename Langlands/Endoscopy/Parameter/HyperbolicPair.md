# Enlarging a parameter by two equal self-dual blocks

`HyperbolicPairStatement` isolates the linear algebra of inserting a GL
factor in a classical parameter. The application is to the intermediate
Levi in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets*, §6.2, pp. 104–105. The formulation
uses the conjugation and parity conventions of `ConjugateDuality` and
works for any `LocalKind` and Weil group in `LocalGL`.

Let $D$ be conjugation data on the Arthur source, and let $\varepsilon$
be either sign. Suppose $\rho$ and $\sigma$ are Arthur parameters of
dimensions $m$ and $n$. Require $\rho$ to have parity $\varepsilon$ if
$m\ne0$, and $\sigma$ to be conjugate self-dual with respect to $D$.
There is an Arthur parameter $\tau$ in any dimension $N=m+(n+n)$ of
parity $\varepsilon$ such that, for each source element $g$,

$$
\operatorname{tr}\tau(g)=\operatorname{tr}\rho(g)+2\operatorname{tr}\sigma(g).
$$

For the untwisted conjugation data, $\det\tau=\det\rho$ as characters.
The freedom at $m=0$ allows the sign of the larger group to be used at
an empty residual parameter. The assertion concerns representatives and
traces. It makes no assumption on a packet table or on irreducibility of
$\sigma$.
