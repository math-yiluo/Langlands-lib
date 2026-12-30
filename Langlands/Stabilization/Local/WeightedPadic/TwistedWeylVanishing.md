# Weyl vanishing by averaging on compact open orbits

`TraceCriterion.weylOfRegularConull` proves `WeylOfRegularConull` from
`TwistedRegularConull`. It obtains the vanishing implication `Weyl` for
integrable functions under the hypothesis `RegularConull`. This is a
measure-theoretic argument for the consequence needed from twisted Weyl
integration (Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2, §4.1, pp. 102–103). It does not evaluate the Weyl
coefficients.

## Choosing a piece of each closed orbit

`OrbitCut.integral_zero` works with a second countable locally compact
Hausdorff group, a compact open subgroup $K$, a two-sided Haar measure
$dg$ and a continuous twisted conjugation action $p^g$ on the group that
preserves $dg$. We use $(p^x)^y=p^{xy}$.

Call an open set good for $p$ if it meets the orbit of $p$ and all points
of that intersection lie in one $K$-orbit. This property is invariant
under moving $p$ along its orbit. It is measurable in $p$. Meeting the
orbit is an open condition. For fixed $x,y$, the condition that $p^x$
and $p^y$ are in the same $K$-orbit is closed by projection along compact
$K$. Requiring this whenever both points belong to the open set gives
an intersection of closed conditions over all $x,y$.

For a closed orbit, `isOpenMap_conj_rangeFactorization` makes the image
of $K$ open relative to the orbit. Thus a countable basis has a good
member. Take the first such member, then the first element $\sigma(p)$
of a dense sequence with $p^{\sigma(p)}$ in that member. The searches
use index zero if no witness exists, so they define measurable functions
everywhere. On each closed orbit the first search is constant and
`OrbitCut.selector` puts all the selected points in one $K$-orbit.

## Normalizing the quotient measure

For fixed $p$ put $Z=Z_p$ and $t(g)=g\sigma(p^g)$. If $t(x)\in K$ for
some $x$, the selector gives $p^{t(g)}=p^{t(x)k}$ for some $k\in K$
for every $g$. Hence $zt(g)\in K$ for a suitable $z\in Z$
(`transport_cut`). Since $t(ag)=at(g)$ for $a\in Z$, the set of $a$ with
$t(ag)\in K$ is $(Z\cap K)z$. The stabilizer Haar measure $da$ is right
invariant and gives the compact open subgroup $Z\cap K$ positive finite
mass $b$. Thus `normalized_cut` supplies the quotient normalizing function
$g\mapsto b^{-1}1_K(t(g))$. If no such $x$ exists, the cutoff is zero.

## Comparing integrals

Let $h$ be the integrable function in the assertion, and $v$ a measurable
representative equal to $h$ outside a measurable null set $N$. The map

$$
 (p,g)\longmapsto (p^g,g\sigma(p^g))
$$

preserves product measure by first changing $p$ at fixed $g$, then right
translating $g$ at fixed first coordinate (`shear`). In particular, for
almost every $p$, almost every $g$ has $p^g\notin N$. Where the cutoff is
nonempty, `IsCompatible.eq_map_withDensity` transports this avoidance to
the quotient by $Z$. Thus `orbit_zero` can use the assumed orbital
vanishing for $h$ to obtain vanishing for $v$ on these orbits. The
quotient integral formula with the normalizing function and cancellation
of $b^{-1}$ give

$$
 \int_G v(p^g)1_K(g\sigma(p^g))\,dg=0.
$$

The integrand in the two variables is the pullback of the integrable
product $v\otimes 1_K$ by the measure preserving map above. If almost
every orbit is closed with vanishing orbital integral, Fubini gives
$\operatorname{vol}(K)\int h=0$. The volume is positive and finite.

For a rational chart, reductive unimodularity gives the invariance under
$p\mapsto g^{-1}p\alpha(g)$, and van Dantzig gives $K$. On the conull
locus supplied by the hypothesis, `semisimpleOrbitProper` gives a proper
map from the neutral quotient whose range is the full orbit, hence closed.
`Source.discriminant_ne_zero` cancels the discriminant factor, so the
argument applies using the prescribed full stabilizer measures.
