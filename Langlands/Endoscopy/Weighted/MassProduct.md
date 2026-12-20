# Positive mass from adjacent chamber factors

`MassProductStatement` is a measure estimate for the product in Arthur,
*The local behaviour of weighted orbital integrals*, §4 (4.1)–(4.3),
pp. 240–241. Arthur compares the norm of a corrected extremal vector
with the product of successive ratios along a gallery to a chamber
where the weight is dominant. Each ratio has its own favorable coordinates
for applying the rank one analysis of §3, Lemma 3.1, pp. 239–240.
The estimate below isolates what is needed for `PositiveMass` in the
polynomial approach to the weighted integrals of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2 (3),
pp. 187–189 and II.1.5, pp. 194–196. It does not assert the continuity
of coordinate changes of Arthur's Lemma 4.2. The module states the
estimate without proof.

## A single factor

`Joint ν μ π` means the two projections of $π$ preserve measure, with
images $ν$ and $μ$ respectively. The intended $ν_b$ is the common orbital
measure including its discriminant factor. For a measurable factor
$r_b$ on the orbit and a measurable region $D_b$, `InChart` supplies
coordinates $y$ with fixed measure $μ$ and a fixed measurable set $L$
of finite measure. Eventually in $b$, almost every pair $(x,y)$ for the
joint measure with $x∈D_b$ satisfies $y∈L$ and $r_b(x)=h_b(y)$. Each
$h_b$ is measurable and its limit along the parameter filter is finite
and strictly positive almost everywhere on $L$.

`FactorMassStatement` says that, for every positive tolerance, there is
one compact subinterval of $(0,∞)$ outside which the factor on $D_b$ has
orbital measure below that tolerance for all sufficiently late $b$.
Indeed, failure would give a sequence $b_n$ tending to the countably
generated filter with excessive exceptional measure for intervals
$[1/(n+1), n+1]$. The exceptional indicators in coordinates tend to zero
almost everywhere on $L$. Dominated convergence and the two marginal
identities give the contradiction.

## A product on the reference chart

`ProductChart` supplies a measurable $E⊆K$ of finite positive reference
measure. Eventually almost every pair $(x,z)$ with $z∈E$ has $x∈D_b$ and
$W_b(z)=g_b(x)$. In `ProductMassStatement`, $g_b$ is the product of a
finite family of factors as above, possibly empty. Give each factor a
tolerance of $μ(E)/(2(1+\#J))$ for index set $J$. The union of the
exceptional sets has measure at most $μ(E)/2$ on the orbit and hence
also for its preimage under the first projection. On the remaining pairs
over $E$, multiply the lower and upper bounds. The second projection gives
`PositiveMass` with mass at least $μ(E)/2$. The outer measure inequality
for preimages suffices here, so no measurability of $W_b$ or $K$ is needed.
The argument uses only the common orbital marginal across the charts.
