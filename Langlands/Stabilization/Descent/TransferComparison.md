# Comparing the two transfer factors

`TransferComparisonStatement` isolates the cohomology and product argument
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.6.10, pp. 868–871, for a fixed global $d$, parameter $j$ and
choice of $h$. It works after the local auxiliary elements have been chosen
as in (3) and (4).

## The two cocycles

Use the continuous total complexes `CoeffComplex` from
`Langlands.Stabilization.TwistedElliptic.TotalZero`, in degrees $-2,-1,0$.
The complex $D$ has just the middle term, representing the adelic classes
of $S_{\bar H}$. The complex $E$ has the last two terms, representing the
adelic classes for $S_{\rm sc}\xrightarrow{1-\theta}(1-\theta)S$.
The map $q$ induces $q_1$ on total degree zero. Let $y$ represent
$V_{\bar S}$ and $x$ represent $(V_S,t_{\rm MW})$.

In the notation of p. 870, `t` is the **class of $t_1$**. The two
coordinate hypotheses express the formulas on pp. 870–871 after quotient
by rational points. The term from $z[d]$ and the rational factors in the
comparison of $V'_S$ with $V_{\bar S}$ disappear. Thus the hypotheses are
\[
 x_{-1}(\sigma)=\frac{\sigma(t_1)}{t_1}q_{-1}(y_{-1}(\sigma)),
 \qquad x_0=g(t_1),
\]
where $g$ is the differential of $E$. Let $p,s$ be the characters
associated to $p(j),\bar s$ respectively. The duality of $p_1,q_1$ and
VII.6.4 supply $p\circ q_1=s$. The conclusions include
$[x]=q_1([y])$ and $p([x])=s([y])$, giving (5) in the notation of the
last display on p. 871.

## Local products and limits

Take finite supports $S$ for the local $\Delta_{II}$ ratios and their
limits, and $T$ for the outside-$V$ normalized corrections and $\omega(h_v)$.
Trivial factors can be included. The finite set $R$ indexes the global
orbits of indivisible restricted roots. For each $r$, let $W_r$ consist
of places of the corresponding root field over $S$, using `below` for
the projection. Include all nontrivial values
$\chi_{r,w}(c_r)$ in these sets. Their product for fixed $r$ is assumed
to be one by the global character product formula.

Along a nontrivial filter of test parameters the local $II_v$ ratios
have the limits $\prod_r\prod_{w\mid v}\chi_{r,w}(c_r)$ on p. 869.
The two global $\Delta_{\rm imp}$ factors tend to $p([x])^{-1}$ and
$s([y])^{-1}$. The normalized corrections tend to $\omega(h_v)$.
Assume the ratio defining $\delta_j[d_V,h]$ tends to $\delta$ and
eventually factors as the product of the $II_v$ ratios, the quotient
of the two global factors, and the normalized corrections.
Then the product of the $II_v$ ratios tends to one and
$\delta=\prod_{v\in T}\omega(h_v)$.

The transfer-factor decompositions, the cochain formulas modulo rational
points, the dual parameter identity and the local calculations leading to
these limits are inputs. The implication applies also when the corrections
outside $V$ are constant in the test parameter, as in VII.6.10.
