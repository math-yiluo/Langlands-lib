# Specializing two normalized orbit vectors at a common point

`Langlands.Endoscopy.Weighted.Unramified.orbitSpecialization` proves both
clauses of [OrbitSpecializationStatement](OrbitSpecialization.md). The
argument uses a common affine parametrization of the orbit and the stated
pointwise bounds. The first clause removes the primitive wall factors from a
vector identity. The second applies this to two symmetric normalizations and
constructs [CommonOrbitVector](RootOrders.md) for the comparison in MW II.1.3.

## Removing the walls

Write $v(b,x)=u(b)w(b,x)$. For each $x$ in the open set $U$ from
`OrbitBounds`, take an eventual bound $B_x$ for $\|w(b,x)\|$ near one in
$T$. Continuity of $u$ at one gives the eventual bound
$C_x=(\|u(1)\|+1)B_x$ for $\|v(b,x)\|$. The lower-bound witness $x_0$
ensures that $U$ is nonempty.

For a finite set $s$ of wall indices put
$$
  d_s(b)=\prod_{i\in s}(b^{\beta_i}-1).
$$
`cancelVector` starts with functions $f_k$ in `TorusCancellation.space`
satisfying $f_k(b,x)=d_s(b)v_k(b,x)$ near one in $T$, simultaneously for
all $x,k$. It proceeds by induction on $s$. For $s=\varnothing$ the
identity already gives the desired functions. Otherwise choose $j\in s$.
For fixed $k$ and $x\in U$, the sup norm bound implies
$$
  \|f_k(b,x)\|\leq \|d_s(b)\| C_x
$$
near one in $T$. Both sides are continuous in $b$. For every $y$ sufficiently
near one the inequality holds near $y$ within $T$. Density makes this filter
nontrivial, so taking limits gives the inequality at $y$
(`eventually_le_of_dense`). In particular $f_k(b,x)$ vanishes on the wall
$b^{\beta_j}=1$ near one. The neighborhood may depend on $x$.

[Wall division](TorusCancellationProof.md) for the primitive character
$\beta_j$ now gives $f_k(b,x)=(b^{\beta_j}-1)g_k(b,x)$ for all $b,x$, with
$g_k$ in the same space and hence with the same degree bound in $x$. On $T$
the wall factor is nonzero, so canceling it gives the induction hypothesis
with wall indices $s\setminus\{j\}$. This also handles repeated characters.

`specializeVector` applies the induction to all indices in `WallNumerator`.
The resulting vector $g$ agrees with $v$ near one in $T$ for all $x$. At
$x_0$ we therefore have $\|u(b)\|c\leq\|g(b,x_0)\|$ there. Each coordinate
of $g(\cdot,x_0)$ is continuous by `space_continuous`, and $u$ is continuous
at one. Passing to the limit along $T$ gives
$$
  0<\|u(1)\|c\leq\|g(1,x_0)\|,
$$
so some coordinate is nonzero. These estimates use only continuity of the
norm, even though the statement assumes an ultrametric field.

## Choosing a common point

Let $Q$ and $Q'$ denote the two `rootOrderProduct` functions.
`scaleNumerator` multiplies the numerators by the corresponding product,
keeping $u$ and $d_s$ unchanged. Indeed `torusEval_zsmul` identifies the
$m_j$-th power of a character with the character $m_j\alpha_j$, so
[`multiplies_factor`](ExtremalCoordinatesProof.md) applies to the product
of powers of symmetric differences.

Apply `specializeVector` separately to $Qw$ and $Q'w$, obtaining vectors
$f,g$. Choose coordinates $k,l$ nonzero at their respective witnesses over
one. By `space_exists_polynomial`, $f_k(1,x)$ and $g_l(1,x)$ are evaluations
of nonzero polynomials $P,R$. Their product is nonzero. Over the infinite
field $F$, `MvPolynomial.funext` gives a point $x$ at which $PR$ evaluates
to a nonzero value. This argument requires no intersection of the two open
sets and allows distinct initial witnesses.

For this fixed $x$, the continuous vectors $f(\cdot,x)$ and $g(\cdot,x)$
are both nonzero at one. Intersecting the two eventual identities and
commuting the scalar actions gives, near one in the same dense set $T$,
$$
  f(b,x)=Q(b)\,v(b,x),\qquad g(b,x)=Q'(b)\,v(b,x).
$$
Thus the common generic vector is $b\mapsto u(b)w(b,x)$.
