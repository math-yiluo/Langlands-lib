# Transversality over a finite subfield

Let $K/k$ be an extension of finite fields, with $k$ perfect of prime
characteristic. Let $P=(x,v)$ be polynomial value and velocity data over
$K$ in auxiliary variables $Z$ and parameters $Y$. Consider the chart
$g_i(Z,Y)=0$ with $u_0(Z,Y)\ne 0$ and distinguish the locus $B=0$. For a
squarefree polynomial $f$ over $k$, `PolynomialJet.Transverse` requires
every zero of $f(x)$ on this chart to have both $B\ne 0$ and
$$
 D_v f(x)=\sum_j (\partial_j f)(x)v_j\ne 0.
$$
When $B=0$ marks branch points and the velocity represents differentiation
along the remaining curve up to a nonzero factor, these are the conditions
for avoiding the branch points and meeting the equation simply elsewhere.

`FullRank` imposes the following conditions at points of the open chart
in field extensions of $K$, with compatible $k$-algebra structures. It is
tested in the maximum universe of the parameter, auxiliary and equation
indices.

* At $B=0$ the evaluated values have an affine presentation in $Y$ with
  independent rows and coefficients algebraic over $k$.
* At $B\ne 0$ the combined velocities and values have such a presentation
  with coefficients algebraic over $k[t]$ for some single field element
  $t$.

`exists_transverse` assumes this condition and a common bound $d$ for the
total degrees of the coordinates of $P$, the $g_i$, $u_0$, $B$ and $f$.
For fixed finite parameter, auxiliary and equation index types there is
a bound depending only on these types and $d$. When $|k|$ exceeds the
bound there is a tuple in $k$ giving transversality in every extension
field of $K$ in the chosen target universe.

## Proof

A failure of transversality is a solution of
$$
 g_i=0,\qquad f(x)=0,\qquad B D_v f(x)=0,\qquad u_0\ne 0.
$$
The two additional equations are indexed by the two extra elements in a
double option type. The degree estimates for polynomial jets bound all
these polynomials by $d^2+2d$. At a parameter tuple forming a transcendence
basis over $K$, `avoids_fixed` excludes $f(x)=0$ at $B=0$, and
`simple_moving` excludes a zero direction at every other zero of $f(x)$.
This verifies the basis test for the displayed system. Apply
`GridSpecialization.bounded_basis` to the image of $k$ in $K$ and lift
the resulting coordinates back to $k$. The single inequation leaves the
excluded locus $u_0=0$ unconstrained.
