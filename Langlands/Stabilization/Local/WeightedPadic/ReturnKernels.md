# Transport through kernels of pointwise tests

For a Levi intertwiner $T$ out of the inducing representation and fixed-space
coordinates $i$, `StandardChart.Return.test` is the linear map
\[
 F_i(x)(g)=T((i x)(g)).
\]
By the parabolic transformation rule and compact factorization, it suffices
to test vanishing for $g$ in the chart compact subgroup (`test_zero`).

Let $D(t)$ be any `IsStandardFamily` from coordinates $i$ to $k$.
The key assertion `preserve` is
\[
 D(t)\ker F_i\subseteq\ker F_k\qquad(t\in S).
\]
For an actual integral, applying $T$ to the weak integral maps its integrand
to zero if $F_i(x)=0$. Uniqueness of the weak integral, using cofinal compact
open subgroups and smoothness of the target, gives `test_integral`. For a
continued fraction, evaluate its numerator on $x$ and apply $F_k$. This
function of the complex twist has a finite Laurent expansion. It vanishes
on a neighborhood in the integral region where the denominator is nonzero,
so it vanishes everywhere by `FiniteExpansion.eq_of_eventually`. Multiplying
by the inverse denominator gives the assertion. Applied to $x-cy$, this
transports the relation $F_i(x)=cF_i(y)$ through the arrow (`move`).

Suppose now $F_i(Yx)=c_T F_i(x)$ for every test into an irreducible admissible
unitarizable representation. Fix $s\in S$ and put
\[
 Z=D(s)YD(s)^{-1}.
\]
Regularity includes invertibility at $s$. Applying `move` to $D(s)^{-1}w$
gives $F_k(Zw)=c_T F_k(w)$. Applying `move` at each $t\in S$ gives equality
after every such test for $D(t)Y$ and $ZD(t)$, and also for $D'(t)Z$ and
$YD'(t)$ with any standard family $D'$ in the reverse direction.

These tests separate coordinates (`test_ext`). Indeed, `separates` from
`IntertwiningInjective` detects every nonzero difference of section values
using admissibility, finite length and unitarizability of the inducing data.
The coordinate maps are injective. Thus `transport` obtains both operator
identities for this single $Z$.
