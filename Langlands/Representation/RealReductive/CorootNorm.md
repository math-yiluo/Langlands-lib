# The squared norm of real coroot coordinates

Let $H$ be a split Cartan of a finite dimensional complex Lie algebra. For each
`ReflectionRoot H` write $h_\alpha$ for its coroot, normalized by
$\alpha(h_\alpha)=2$. Define

$$
D(\mu) = \sum_\alpha \operatorname{Re}\mu(h_\alpha) h_\alpha,
\qquad N(\mu) = \operatorname{Re}\mu(D(\mu))
             = \sum_\alpha (\operatorname{Re}\mu(h_\alpha))^2.
$$

`corootDirection` and `corootNormSq` implement these formulas. The sums include
both signs of each root. This internal choice of quadratic form for comparing
highest weights uses only the normalized coroots of `RegularReflectionOrbit`.
It can be degenerate, in particular on characters vanishing on the derived Lie
algebra. The formula also applies to the empty root system.

The associated pairing $\operatorname{Re}\nu(D(\mu))$ is symmetric. Expanding
coordinate by coordinate gives the addition formula for $N$ and shows that
twice the pairing is at most $N(\mu)+N(\nu)$. A Lie algebra isomorphism
carrying one Cartan to another transports each normalized bracket realizing a
coroot. Its inverse supplies the inverse bijection of roots. Reindexing the
sum proves invariance of the pairing under this transport, hence under the
Weyl group by the lift of root reflections to Lie algebra isomorphisms.

For each root $\alpha$ the Cartan integers make $\alpha(D(\mu))$ real.
Applying invariance to $\mu$ and $\alpha$ under the reflection of $\alpha$
gives

$$
2\operatorname{Re}\alpha(D(\mu)) = N(\alpha)\operatorname{Re}\mu(h_\alpha).
$$

The summand indexed by $\alpha$ in $N(\alpha)$ is $4$, so the two sides
detect the sign of the coroot coordinate even on a chamber wall.
