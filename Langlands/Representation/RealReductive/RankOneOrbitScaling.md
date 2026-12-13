# The unit orbits and dilation of the indefinite rank-one fiber measures

These two lemmas derive the measure identities needed for the rank-one
centralizer comparison from the explicit coordinates in
`HarrisShelstadRankOneFiber` and the orbit descriptions in
`HarrisShelstadRankOneOrbitQuotient`. Write $q(x,z)=x^2-|z|^2$ and let $μ_s$
be `rankOneFiberMeasure (-1) s`.

## Nonzero mass

`rankOneUnitMass` concerns the orbits of $p=(1,0)$ and $p=(0,1)$.
Both are closed by `harrisShelstadRankOneClosedOrbits`. At either level
$s=q(p)$, the set $x>2$, $-π<θ<π$ of axial and angular coordinates is open
and nonempty. The radius $\sqrt{x^2-s}$ is positive there, and every image
point belongs to the orbit. Indeed, the positive elliptic sheet requires
$x≥1$, while the split orbit is the full level. The factor $1/2$ in the
pushforward defining $μ_s$ preserves nonzero mass.

## Scaling

`rankOneOrbitScaling` gives the identity, for continuous complex $φ$ and
$t\ne 0$,

$$
\int_{\operatorname{Orb}(p)} φ(t v)\,dμ_{q(p)}(v)
= O_{(t p_1, |t|p_2)}(φ),
$$

where $O$ is `rankOneNormalizedOrbitIntegral 1`.

For $a>0$, the map $(x,θ)\mapsto(a x,θ)$ pulls the polar domain at $a^2s$
back to the domain at $s$. It multiplies the radius by $a$. The pushforward
of axial Lebesgue measure has density $1/a$, and the angular measure is
unchanged. Thus the pushforward of $μ_s$ by dilation by $a$ is
$a^{-1}μ_{a^2s}$. Negation preserves volume and $q$, so
`harrisShelstadRankOneFiberInvariance` gives invariance of $μ_s$ under
negation. This extends the pushforward formula to nonzero $t$ with density
$1/|t|$.

Finally $q(tv)=t^2q(v)$. The condition selecting the elliptic sheet after
dilation is $(t x)/t≥1$, including for $t<0$. The split orbit needs only
the level equation. Restricting the pushforward to these orbits therefore
gives the stated identity, since $\sqrt{|t^2q(p)|}=|t|$ supplies exactly
the denominator in the normalization. The argument uses the Bochner
integral change of variables for measurable maps and makes no assertion
of absolute convergence for an arbitrary continuous test.
