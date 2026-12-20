# A common denominator for the intertwining operator on SU(2,1)

`Langlands.Endoscopy.SU21.intertwiningContinuation` proves
[`IntertwiningContinuationStatement F E`](IntertwiningContinuation.md) in the two
independent universes of the statement. The source is Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §2.7, p. 60, in the display
defining $J(s,\chi,\mu)$ (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
That display uses self-dual Haar measures. The argument below proves the
continuation for arbitrary additive Haar measures on $E$ and the trace-zero
line $E_0$. It constructs the common denominator by subtracting a torus
translate with a scalar chosen to cancel the value at the identity.

## The two weights

Write $\bar b$ for Galois conjugation in $E/F$, $\chi'(b)=\chi(\bar b)^{-1}$
for `reflected F χ`, and

$$
 W_s(b)=\chi(b)\mu(\bar b/b)|b|_E^{s+1},\qquad
 W'_{-s}(b)=\chi'(b)\mu(\bar b/b)|b|_E^{1-s}.
$$

These are the weights of the initial and reflected normalized inductions.
For a uniformizer $a$ of $E$, set

$$ d(s)=W'_{-s}(a)-W_s(a). $$

Both terms are entire by the exponential formula for `TateRecovery.absPower`.
Unitarity of both inducing characters gives
$|W_s(a)|=|a|_E^{1+\Re s}$ and $|W'_{-s}(a)|=|a|_E^{1-\Re s}$.
Since $0<|a|_E<1$, the first modulus is strictly smaller for $\Re s>0$.
This proves `denominator_ne`. The choice of $d$ is independent of the input
section and the point of evaluation.

## A section that vanishes on the closed cell

For an [entire section](EntireSection.md) $f$ and fixed $g$, put

$$ h_s(u)=f_s(u m(a)g)-W_s(a)f_s(ug). $$

Right translation preserves the left transformation law and simultaneous
local constancy. The scalar $W_s(a)$ is entire, so $h$ is an entire section
of the initial induction (`entire_difference`). Its value at $1$ vanishes
by the transformation law and $n(0,0)=1$ (`difference_one`).

`Continuation.compact_cell` shows that a single compact set in $E\times E_0$
contains the supports of all $(x,y)\mapsto h_s(w^{-1}n(x,y))$. It uses the
compact set $C$ given by [`cover`](JacquetProof.md) at $1$. Every point
$w^{-1}n(x,y)$ either belongs to $C$ or equals $m(b)n(v,z)u$ with $u\in C$.
Let $D$ consist of those $u\in C$ for which $s\mapsto h_s(u)$ is nonzero
as a function. Simultaneous local constancy makes the zero fibre open,
so $D$ is compact.

Write $(r_0,r_1,r_2)$ for the last row of $u$. If $r_0=0$, the identity
$r_0\bar r_2+r_2\bar r_0=r_1\bar r_1$ forces $r_1=0$. Then $u$ belongs to
$MN$ by `upper_decomp`, so $h_s(u)=0$ for every $s$. Thus $r_0\ne0$ on
$D$, and the map

$$ u\longmapsto \big(r_1/r_0,\ \mathrm{skewPart}(r_2/r_0)\big) $$

is continuous there. Left multiplication by $m(b)n(v,z)$ scales the entire
last row by $\bar b^{-1}$ and preserves these coordinates. On $w^{-1}n(x,y)$
they are $(x,y)$, since the last row is $(1,x,x\bar x/2+y)$. These facts use
the row and continuity lemmas from [`TestSectionProof`](TestSectionProof.md).
Whenever the cell value is nonzero for some $s$, its representative in $C$
lies in $D$ by the transformation law. The image of $D$ under the displayed
map therefore gives the required compact set $K$.

## Entire evaluation and smoothness

Define the numerator by the product-measure integral

$$ j_s(g)=\int_{E\times E_0} h_s(w^{-1}n(x,y))\,d(dx\otimes dy)(x,y). $$

The map from $(x,y)$ to the whole function of $s$ is locally constant by
`continuous_n` and the section condition. On $K$ it takes finitely many
values $q$, each an entire function. Its fibres in $K$ are compact and
measurable, and the integrand vanishes off $K$. Integrating the corresponding
finite sum of indicator functions gives $j_s(g)=\sum_q \operatorname{vol}(K_q)q(s)$,
where $K_q$ is the fibre of $q$ in $K$. This is `Continuation.entire_integral`
applied in `entire_numerator`.

For simultaneous smoothness, `stable` applies `eventually_mul_right_eq`
to the function $u\mapsto(s\mapsto f_s(u))$ on the compact set supplied
by `cover` at $g$. The induction law extends this right invariance to all
$w^{-1}n(x,y)g$, with one neighbourhood of $1$ for all $s,x,y$. Intersecting
with the neighbourhood obtained at $m(a)g$ yields invariance of the entire
difference under $g\mapsto gk$ for $k$ in that intersection. Integration
proves `smooth_numerator`.

## Comparison and uniqueness

For $\Re s>0$, [`jacquet`](JacquetProof.md) gives product integrability
of both cell restrictions in the difference. Fubini's theorem identifies
their integrals with the iterated integrals defining `intertwine`. Writing
$J_s f_s$ for this operator, `intertwine_law` yields

$$
 j_s(g)=J_s f_s(m(a)g)-W_s(a)J_s f_s(g)=d(s)J_s f_s(g).
$$

By `comparison` and the same transformation law,
$j_s(m(b)n(x,y)g)=W'_{-s}(b)j_s(g)$ in this half-plane. Both sides are entire
in $s$, hence agree everywhere by the identity theorem (`entire_ext`, using
agreement near $1$). Substituting $s=-t$ now gives the required induced
family at parameter $t$, including at zeros of $d$. Finally any two such
numerators for this denominator agree at each $g$ on $\Re s>0$. Composing
their reflected entire evaluations with negation gives entire functions of
$s$, so the same identity theorem gives uniqueness on all of $\mathbb C$.
