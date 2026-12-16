# The coroot index modulo the Levi and the action differences

`quotientOrbitIndex` proves `QuotientOrbitIndexStatement` from
[CorootOrbit](CorootOrbit.md). This is the rational quotient calculation
in the corrected coefficient of Waldspurger §6.3, with the lattices in the
second cocharacter space. The proof uses the given `SimpleCorootMatching`.
It allows central directions and fractional scales.

## One generator for each omitted orbit

Let $q$ be the projection from $Y_{2,\mathbb Q}$ by `M.relations`.
Index the second simple coroots by the first simple set via the matching
$e$, and denote their rationalizations by $v_i$. For each orbit label
$u\notin L$ choose a representative $i_u$ and put $w_u=q(v_{i_u})$.

The action on cocharacters uses the inverse of the contravariant
coweight map. `act_mul` and `act_vec` show that this is a left action
and that $\gamma v_i=v_j$ whenever $\gamma$ carries $i$ to $j$ on the
first side. Thus $q(v_i)=w_u$ whenever $i$ has omitted label $u$, since
$v_i-\gamma v_i$ belongs to the relations. A label in $L$ gives
$q(v_i)=0$ by the second Levi condition.

## Separating the surviving generators

The action differences in `M.relations` come from the **whole** rational
cocharacter space. To rule out further relations among the $w_u$,
`liftValues` constructs linear forms on the quotient. Take any
$a:\Omega\to\mathbb Q$ vanishing on $L$. The $v_i$ are independent by
integral simple coroot independence and flatness of $\mathbb Q$ over
$\mathbb Z$. Use the basis of their span to prescribe
$f(v_i)=a(\operatorname{orbit}(i))$, then extend $f$ linearly to the
whole space. Average this extension by setting
$$
  F(x)=\frac{1}{|\Gamma|}\sum_{g\in\Gamma} f(gx).
$$
Right translation permutes the summands, so $F$ kills every action
difference. The prescribed values are constant on orbits, so $F$ still
has these values. In particular it kills the simple Levi coroots. By
`leviSpan₂` it kills every integral Levi coroot after rationalization,
and hence also their rational span. Thus $F$ descends through $q$.
Taking $a$ to be the indicator of each omitted label in turn recovers
the corresponding coefficient of any relation among the $w_u$. This
proves their rational independence.

## The two integral images

By `fullSpan₁` and `fullSpan₂`, mapping the full lattices amounts to
taking the integral spans of the images of the simple coroots.
`imageLattice` removes the zero generators and replaces equal images
on each omitted orbit by the single chosen representative. The scale
condition on $\psi$ and linearity of $q$ give
$$
  S_1=\sum_{u\notin L}\mathbb Z\, b(u)w_u,\qquad
  S_2=\sum_{u\notin L}\mathbb Z\, w_u.
$$
The averaging above only constructs separating forms. The actual image
generator $w_u$ is the class of a single simple coroot, so no orbit size
enters the index. Applying [diagonalIndex](DiagonalIndex.md) proves
commensurability and gives
$$
  [S_1:S_2]^{-1}=[S_2:S_1]=\prod_{u\notin L} b(u).
$$
The first equality reverses the two coset counts in `relativeIndex`.
With no omitted orbits both spans are zero and the empty product is one.
