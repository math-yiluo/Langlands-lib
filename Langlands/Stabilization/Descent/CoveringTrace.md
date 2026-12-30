# Truncation and the trace identity under a covering

`CoveringTraceStatement` treats Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, VII.4.4 (2)–(4), pp. 801–803.
It gives the trace comparison used in `CoveringUnipotent.Expansion`.

`Quotients` uses two finite measures of positive total masses $t,t^\star$,
representing the modified Tamagawa numbers. The downstairs space is
understood after passage to the quotient on which the functions invariant
under the centre and the outside compact subgroup are defined. The maps
$q_i$ represent $x\mapsto q(x)u_i$ with this projection. The two
descriptions of the measure of the intermediate quotient, pushed to
the downstairs space, are the hypothesis

$$
  \sum_{\Delta/q^\flat(\Delta^\flat)}\mu
     = c \sum_{i\in I}(q_i)_*\nu
$$

for a finite scalar $c$ and finite nonempty representative set $I$.
The left side is a sum of measures and allows infinitely many cosets.
The conclusion gives finite index and, for strongly measurable functions
integrable against each of the indicated image measures,

$$
 \frac{1}{t}\int f\,d\mu =
 \frac{1}{t^\star |I|}\sum_{i\in I}\int f(q_i(x))\,d\nu(x).
$$

`AtOrigin` takes the polynomial asymptotic on a ray in the truncation
cone at integer distances $n$. Its value is the evaluation of the
polynomial at zero. The parameter downstairs is $T_0+nH$. Each ray
upstairs starts at $T_0(u_iK^\star)$, accounting for the translation
on p. 802. `Kernels` assumes the polynomial asymptotics, eventual
measurability and integrability as above and the eventual pullback
identity with character value $w_i$, almost everywhere. Under these
conditions the same normalized comparison holds for the values
at zero with weights $w_i$.

`Analytic` specializes these data to each Levi, using the same measures
for all tests of that Levi and the product of inside and outside character
values. This implies `Expansion.Traces`. For a centralizer, `Realized` also requires a
Levi expansion containing the specified centralizer pair. Independently
of `Analytic`, `Expansion.Expands` requires both geometric expansions
of VI.2.2 (1), including the translated tests and the outside levels.
`CoveringSplitting.OnGenerators` requires the character square and
relative measure data of `CoveringLeviRatio.Measures` at each proper
Levi as well as paired splitting formulas on unipotent generators.
Under these hypotheses the last assertion uses `CoveringLeviRatioStatement`, `CoveringSplittingStatement`
and `CoveringUnipotentStatement` to deduce both nonvanishing of the
Tamagawa factor and the comparison of `DescentAssembly.Family.Cover`.
It does not require the existence of a relevant endoscopic index.

Explicitly, for $M=G_{\eta[d]}$, VII.8.3, p. 919 applies VII.4.3 with
$\mathcal A_{M_{\rm SC}}=0$ and $\tau'(M_{\rm SC})=\tau(M_{\rm SC})=1$.
At the given auxiliary set $V'$ the result before VII.8.3 (1) is
$$
 |U[V',d]|^{-1}\sum_{a\in U[V',d]}\omega(a)\,\iota_a^* A_{M_{\rm SC},a}
 = \tau'(M)^{-1} A_M,\qquad
 \tau'(M)=\tau(M)\operatorname{covol}(\mathcal A_{M,\mathbb Z})^{-1}.
$$
The upstairs coefficient uses the level conjugated by $a$. The direct
character multiplies the dual pullback. The character of $h[d]$ is
inserted separately in the sum over rational representatives.

Constructing the quotient measures from the adelic groups, proving the decomposition up to the
constant, and proving the kernel identity and the existence of the
asymptotics remain inputs.
