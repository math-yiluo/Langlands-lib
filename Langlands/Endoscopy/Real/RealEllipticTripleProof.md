# A diagram-fixed principal triple in type D

`realEllipticTriple` proves [RealEllipticTripleStatement](RealEllipticTripleStatement.md) for every $m>0$. Write $d_i$ for the grade of axis $i$, $H$ for the diagonal matrix with entries $2d_i$, and $F$ for the matrix of `EllipticKilling.nilpotent m`. The proof constructs the raising matrix $E$ from $F$ and verifies the three brackets directly. It uses the normalization in the [definition of the lowering element](RealEllipticKillingStatement.md) without assuming the Killing form identity.

## The lowering matrix

Each wall contributes a matrix unit and the negative of its reflection across the paired axes. By `EllipticFiltration.gap` both units lower grade by one. The lemma `lowering_entry` gives

$$
 F_{ij}=\frac{1}{4m}
 \begin{cases}
  1 & d_j-d_i=1,\quad d_j>0,\\
  -1 & d_j-d_i=1,\quad d_j\leq 0,\\
  0 & \text{otherwise}.
 \end{cases}
$$

Indeed, for $d_j>0$ the step from $j$ to $i$ is either a consecutive ordinary difference or one of the two walls from grade one to grade zero. `wall_of_step` constructs the wall and `EllipticKilling.root_ext` gives uniqueness. A reflected unit has strictly negative row grade, so it cannot contribute here. For $d_j\leq 0$, use $F_{ij}=-F_{j^*i^*}$, where $i^*$ is the opposite axis of grade $-d_i$.

## The raising matrix

Give each axis of grade $d$ weight $u(d)$, equal to $1/2$ at zero and $1$ elsewhere. Define

$$
 E_{ij}=(4m)^2 u(d_i)u(d_j)\bigl(m(m+1)-d_i d_j\bigr)F_{ji}.
$$

The multiplier is unchanged under $(d_i,d_j)\mapsto(-d_j,-d_i)$, so this matrix is skew for the paired form. The choice of polynomial implements the coroot coefficients in the statement page. For the ordinary step with upper grade $d=m-k$ and lower grade $d-1>0$, the polynomial is $(k+1)(2m-k)$. For each fork step, the weight at zero gives the coefficient $m(m+1)/2$. This also handles $m=1$, when the two fork steps are the only simple roots.

Both matrices are real and depend only on the two grades, so exchanging the axes of grade zero fixes them. Their supports give $[H,E]=2E$ and $[H,F]=-2F$ by `EllipticTriple.bracket`. The first ordinary axis has grade $m$, hence $H\ne 0$.

## The commutator

For an axis of grade $d$, only intermediate axes of grade $d-1$ can contribute to $(EF)_{ii}$. In each product $E_{ij}F_{ji}$ the two normalization factors cancel (`step_product`). `mass_sum` shows that the weights over any grade from $-m$ through $m$ sum to one. Each nonzero grade occurs once and grade zero occurs twice. Consequently `forward_diag` gives

$$
 (EF)_{ii}=u(d)\bigl(m(m+1)-d(d-1)\bigr).
$$

At $d=-m$ the sum is empty and the polynomial vanishes. By `EllipticKilling.reverse_product`, $(FE)_{ii}=(EF)_{i^*i^*}$. Subtracting the same formula at $-d$ gives $2d\,u(d)=2d$.

Both products vanish between different grades. Distinct axes of equal grade are opposite to each other, so the corresponding commutator entry equals its own negative by skew symmetry. Thus $[E,F]=H$, completing the triple.
