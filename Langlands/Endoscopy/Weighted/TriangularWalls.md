# Clearing denominators in triangular coordinates

`TriangularWallsStatement` states two algebraic results used to study the
weight in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.5, pp. 194–196. Their motivation is the unipotent
substitution and the subsequent evaluation on a highest weight vector
in Arthur, *The local behaviour of weighted orbital integrals*, §3,
(3.1)–(3.3) and (3.8), pp. 236–239. This module gives a sufficient
system of equations for clearing denominators. It leaves the choice of
coordinates and the verification of these equations for a given group
as separate geometric inputs.

For a split torus parameter $b$ and integration variables $z$, `space F I ι k`
consists of Laurent polynomials in $b$ of polynomial degree at most $k$
in $z$. Write $W_β(b)=\prod_j(b^{β_j}-1)$ for `walls β`. Products allow
repetitions and the empty product is one. A graded linear equation with
matrix $1-b^β(1+N)$ for nilpotent $N$ motivates the powers of wall factors.
Its inverse is a finite geometric series in $b^βN/(1-b^β)$ divided by
$1-b^β$ wherever the latter is nonzero.

* `generated T δ y D f` requires a finite linear combination of terms
  $p(b,z)\prod_s y_{j_s}(b,z)$ with $p$ in degree at most $k$ and
  $k+\sum_s δ_{j_s}\le D$. The equality with $f$ must hold for all $z$
  simultaneously near one within $T$.
* `Triangular T δ y` imposes such an expression of degree at most $δ_i$
  for $W_β y_i$ in earlier coordinates. Each stage has its own list of
  nonzero characters and $W_β$ must be nonzero everywhere on $T$.
  `TriangularOutput` allows a subsequent expression for each output,
  using all the coordinates, with a common bound $D$.

Over a nontrivially normed field of characteristic zero,
`PrimitiveWallsStatement` factors an arbitrary list of nonzero characters
as $W_β=uW_α$ globally, with each $α_j$ admitting an integral cocharacter
pairing to one. The scalar $u$ is continuous at one with $u(1)\ne 0$.
Indeed dividing a character by its positive content $m$ gives a geometric
sum whose value at one is $m$. Its norm can differ from one.

`TriangularOutputStatement` asks for one such primitive list and scalar
for the whole finite output vector $w$, with $W_α$ nonzero on $T$.
For every component there must be a numerator in `space F I ι D` equal
to $uW_α w_k$ near one within $T$, uniformly in the integration variables
and components. Clearing denominators in increasing order of the stages
preserves the degree bound because the extra wall factors have degree zero
in $z$. Neither statement asserts cancellation of poles in $b$.
