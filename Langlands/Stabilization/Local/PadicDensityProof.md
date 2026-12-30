# Proof of dense proportionality and descent

`PadicKey.padicDensity` proves [DensityStatement](PadicDensity.md).
At an auxiliary row $p$, write $D_p$ for the transferred constant term
and $N_p$ for the epsilon value. Both are complex linear forms on
`tests00`. Equation (3) of Mœglin–Waldspurger X.7.7 says that
$D_p(f)=0$ implies $N_p(f)=0$. Under `LocalCondition`, density of the
rows satisfying this implication for **all** allowed tests is equivalent
to the existence of locally constant multipliers as in (1).
The global construction of tests, the density assertion for a given
comparison and the verification of `LocalCondition` remain separate.

## Topology of the rows

Write $P$ for the auxiliary projection on rational points and $R$ for
the row space. If $P(x)=P(y)$ then $yx^{-1}$ lies in the kernel of $P$,
so $y$ is a translate of $x$ by the central torus. This translation
preserves regularity, and the strong regularity condition on the
projection is unchanged. Hence every lift of a point in $P(R)$ belongs
to $R$. For an ambient open set $W$ this gives
$$
  P(R\cap W)=P(R)\cap P(W).
$$
The auxiliary action supplies openness of $P$. Thus `downstairs_open`
gives openness of the restricted map $\pi:R\to P(R)$ for the induced
topologies. Its codomain is exactly `baseRows`.

For each weighted datum, `has_matches` chooses a test representative of
the transferred class and uses `matchesTests` to verify its row identities.
This supplies the matching hypothesis of
[`auxiliary_local`](AuxiliarySumProof.md), so compact auxiliary values
are locally constant under the given `DescentLaws`.

Fix $f$ and a row $p$ with $N_p(f)\ne 0$. Take the compact slice of the
epsilon class at the height $h_p$ of $p$. By
[`almostAuxiliaryRestriction`](AlmostAuxiliaryProof.md) its auxiliary
value at $r$ is $1_{h_p=h_r}N_r(f)$. This value agrees with $N_p(f)$
at $p$ and stays nonzero nearby. Thus $N_r(f)$ also stays nonzero.
If $D_p(f)=0$, local constancy of the compact value $D_r(f)$ preserves
this equality nearby. The same $f$ therefore witnesses failure of the
kernel inclusion on a neighborhood. This proves closedness of the
kernel locus and completes `rowTopology` without using `LocalCondition`.

## Local constancy and descent

Density now implies the kernel inclusion at every row. If $D_p(g)\ne 0$,
apply it to $D_p(g)f-D_p(f)g$ to obtain the unique scalar
$N_p(g)/D_p(g)$. If $D_p=0$, the inclusion gives $N_p=0$, and the
normalization selects zero. This gives pointwise existence and uniqueness.

Write $a(p)$ for the normalized scalar. Where $D_p(g)\ne 0$,
[`almostAuxiliaryRecovery`](AlmostAuxiliaryProof.md) applied to $g$
gives local constancy of $a$ on the open set $\{r\mid D_r(g)\ne 0\}$.
When $D_p=0$, `LocalCondition` gives a neighborhood on which $N_r=0$
as a linear form. Zero is a normalized scalar throughout this neighborhood,
even where $D_r\ne 0$, so uniqueness forces $a$ to vanish there.

For a central translation followed by geometric conjugacy,
[`covariance`](PadicKeyProof.md) transports the proportionality equation
with its scalar unchanged. `auxiliaryCovariance` multiplies the
constant-term form by the inverse central character, preserving vanishing
of the entire form. Uniqueness thus identifies the two normalized scalars.
In particular $a$ is constant along each fibre of $\pi$.

Choose a section $j$ of $\pi$ and set $b=a\circ j$. Fibre constancy
gives $b\circ\pi=a$. For every $S\subseteq\mathbb C$,
$$
  b^{-1}(S)=\pi(a^{-1}(S)).
$$
The right side is open since $a$ is locally constant and $\pi$ is open.
This proves local constancy of $b$ without any continuity assumption on
$j$. Doing this for each datum gives a normalized family in `KeyOne`.
Surjectivity of $\pi$ reduces uniqueness of the normalized family to
pointwise uniqueness upstairs. Conversely any family in `KeyOne`
implies the kernel inclusion everywhere by multiplication by zero,
so the kernel locus is dense. These arguments give `denseCriterion`.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2 (2016), X.7.7, first key hypothesis, equation (1) and
the localization argument on p. 1237, equation (3) on p. 1239,
`moeglin-waldspurger-2016-twisted-stabilization-2`, PDF SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
