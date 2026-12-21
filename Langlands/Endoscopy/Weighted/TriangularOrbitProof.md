# Successive correction of a rational adjoint orbit

`RationalLie.triangularOrbit` proves the [triangular orbit
criterion](TriangularOrbit.md). Write $A(u)=\operatorname{Ad}(j(u))$ and
$F^N=\sum_{m\ge N}\mathfrak g_m$ for the weight filtration of $j\circ\chi$.
The proof works over the original field throughout.

## One rational correction

For $z\in\mathfrak h_r$ with $r>0$, `Orbit.exists_lift` obtains a single
$u\in U_H(\chi)(k)$ such that

$$
A(u)X-X-[dj(z),X]\in F^{d+r+1}\quad (X\in\mathfrak g_d),\qquad
(A(u)-1)F^N\subseteq F^{N+1}.
$$

Use the [positive weight lift](../../GroupScheme/Rational/PositiveWeightLift.md)
for $z$. Agreement in nonpositive weights gives contraction.
`AffineWeil.sectionsCoeffEquiv` transfers the coefficient point to a
rational section and respects the map $j$. In a homogeneous Lie basis the
[orbit coordinate](OrbitCoordinates.md) of output weight $m$ on an input
of weight $d$ is a function of weight $m-d$. For $m\le d+r$ the lift
evaluates it as its value at the identity plus its derivative along $z$.
These are the coordinates of $X$ and $[dj(z),X]$, proving the first
inclusion by vanishing of lower coordinates. For $d\ge N$ and $m\le N$
we have $m-d<r$, so the lift agrees with the identity. Linearity extends
this second calculation from individual weight spaces to their sum.

## Finite descent

The [split torus decomposition](../../GroupScheme/Torus/WeightDecomposition.md)
and injectivity of the power character map make the integer weight spaces
independent. Finite dimensionality bounds the nonzero weights above by some
$B$. The proof uses induction on a natural number $n$ with $B<d+i+n$.
When $n=0$, every perturbation $y\in V\cap F^{d+i}$ is zero and the identity
suffices.

For the induction step choose $z\in\mathfrak h_i$ with
$y-[dj(z),X]\in F^{d+i+1}$ and lift **$-z$** to $u$. The new perturbation
$y'=A(u)(X+y)-X$ belongs to $V$ by stability. It belongs to $F^{d+i+1}$
because it is the sum

$$
\bigl(A(u)X-X+[dj(z),X]\bigr)+(A(u)y-y)+\bigl(y-[dj(z),X]\bigr).
$$

Apply the induction hypothesis at $i+1$ to get $v$ with $A(v)X=X+y'$.
Then $u^{-1}v$ belongs to the contracting subgroup and sends $X$ to $X+y$.
Starting at $i=1$ gives the conclusion.

## Graded subspaces

`triangularOrbit_of_graded` specializes to $d=2$. Assume $V$ is spanned by
its intersections with the weight spaces and every vector in
$V\cap\mathfrak g_{i+2}$ is a bracket $[dj(z),X]$ for some
$z\in\mathfrak h_i$, for each $i\ge 1$. `Orbit.split_first` separates a
vector in $V\cap F^N$ into a vector of $V$ of weight $N$ and a remainder
in $F^{N+1}$. In the proof, splitting the generators of $V$ by weight
first allows an additional summand in weights below $N$. Independence
makes this summand zero. Applying the exact bracket hypothesis to the
weight $i+2$ term supplies the required congruence.
