# Realizing normalized twisted Jacquet traces

`Graded.realization` proves `Graded.Realization` of
[GradedJacquetInputs](GradedJacquetInputs.md) at every representation universe.
For a rational source Levi chart and one Levi test $g$, it constructs one
ambient test $f$ whose twisted trace on every admissible pair $(\rho,A)$
in the statement is the value on $g$ of any specified normalized Jacquet
trace of that pair. The construction does not require a compatible choice
of compact level preserved by the twist.

The proof uses the stable image method of
[`TwistedJacquetTraceCompression`](../../../BaseChange/TwistedJacquetTraceCompression.md).
Here the permutation representation and its stable image use different
levels. This handles a character in the intertwining law as well as the
shift of origin in the rational chart.

## Normalization and levels

Write $U$ for the radical, $D$ for the literal Levi subgroup of the ambient
group $G$, $i$ for the Levi parametrization, $z$ for the image of the Levi
origin and $r(m)$ for `chart.root m`. On the quotient $q:V\to V_U$ let
$\tau$ be the unnormalized action through $i$. The two equations defining
`IsJacquetTrace` imply

$$
  \sigma(g) B q(v) = \tau(g') q(\rho(z) A v),\qquad
  g'(m)=g(m)/r(m).
$$

Indeed $r(1)/r(m)$ from the action multiplies $1/r(1)$ from $B$.
`normalized` tests the integrated identity against every algebraic linear
form. Both integrals use the given Levi measure. The rescaled test is
locally constant with support contained in the original compact support.

Choose a compact open bi-invariance level $L$ for $g'$. The chart gives a
cocharacter defining the parabolic with centralizer $D$ and unipotent
subgroup $U$. The embedding of the Levi on rational points and the basis
of Iwahori contractions allow a compact open $K$ with $i^{-1}(K)\subset L$.
`levels` applies `uniformCompressionStabilization` to obtain the stable
image lifting property at $K$ for each compact level permutation
representation. In `inputLevel` we choose a compact open $J$ inside
$\alpha(K\cap\ker\omega)$, possible by local constancy of the character.
Then $A(V^K)\subset V^J$.

## Universal vector and trace comparison

Let $P=\mathbf C[G/J]$ with unit coset vector $\delta$. The vector
$\tau_P(g')q_P(P(z)\delta)$ is fixed by $K\cap D$. Lift it to a vector
$w\in P^K$ in the stable image of the compressed contracting element.
`rectangularTest` expands $w$ in normalized coset tests for $J$ and
convolves on the right with the normalized indicator of $J$. The resulting
operator has image in $V^K$. On a $J$-fixed vector $b$ its value is
$F_b(w)$, where $F_b:P\to V$ is the intertwiner taking $\delta$ to $b$.

In `compression`, take $b=A v$ for $v\in V^K$. Naturality of stable images,
coinvariants and integrated action gives

$$
  \rho(f)A v \in Z,\qquad q(\rho(f)A v)=\sigma(g)B q(v),
$$

where $Z\subset V^K$ is the stable image. Admissibility makes $V^K$
finite dimensional. The stable image maps bijectively onto
$(V_U)^{K\cap D}$ for the unnormalized action. This space contains the
image of $\sigma(g)B$ by the integrated identity and surjectivity of $q$.
Thus both traces can be evaluated on the indicated finite-dimensional
spaces. The first operator vanishes on the kernel of the restricted
quotient map, since its image there lies both in $Z$ and in the kernel.
The trace of its descent is therefore the full trace, as required.
