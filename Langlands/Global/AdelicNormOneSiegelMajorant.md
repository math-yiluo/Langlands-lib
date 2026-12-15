# Common majorants for norm-one Siegel estimates

Let $Y=G(F)\backslash G(\mathbb A)^1$ and let $p:X\to Y$ be any map.
For a matrix representation $\rho$, `HasFibreSiegelDecay` requires that on
each norm-one Siegel chart and for each natural number $d$ there be a
positive constant $B$ such that
$$
 |f(z)|\le B\sqrt{\delta(a)/\sigma_\rho(x)^d}
 \qquad(p(z)=[x]).
$$
Here $x$ has torus coordinate $a$, $\delta$ is the Siegel modulus and
$\sigma_\rho$ the adelic logarithmic height. The estimate is uniform over
all $z$ above the point represented by $x$.

For connected reductive $G$ and a closed embedding $\rho$,
`exists_fibreSiegelMajorant` gives one continuous real function $g\ge1$
on $Y$, square-integrable for its Haar quotient measure, such that
$|f|\le B_f(g\circ p)$ for every such $f$. No topology or measure on
$X$ is needed.

Choose the chart and exponent from `normOneSiegelDecayIntegrability`.
Choose a compact neighborhood $V$ of one in the norm-one group and put
$U=\operatorname{int}V$. Take the pointwise supremum $b$ of all extended
nonnegative functions on $Y$ bounded at $[xu]$ by
$\delta(a)/\sigma_\rho(x)^d$ for every chart point $x$ and $u\in U$.
The relation $([x],[xu])$ is open by the open quotient map. Thus the local
supremum of $b$ over this relation is measurable. Its lift to the norm-one
group extends by zero to a measurable rational-invariant function on the
adelic group. The chosen chart bound makes its quotient integral finite.
Full support and finite volume now allow the continuous majorant theorem
of `Langlands.Analysis.ContinuousMajorant` to give $g^2\ge b$.

Finally enlarge the right compact factor of the chart by $V$. Subadditivity
up to a constant for logarithmic height and compactness give a uniform
comparison $\sigma_\rho(x)\le L\sigma_\rho(xu)$. The fibre supremum of
$|f/B_f|^2$ then belongs to the family defining $b$ after multiplying the
enlarged chart constant by $\sqrt{L^d}$. This proves the asserted bound.
