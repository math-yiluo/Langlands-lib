# The tangent bracket in trace-zero coordinates

`CentralSimpleUnits.normOneLie` proves `NormOneLieStatement` for a
finite-dimensional central simple algebra $A$ over a field $K$.
Throughout the proof, `tensorPoint` views an affine point over a
commutative $K$-algebra $S$ as an element of $S\otimes_K A$. This map
is multiplicative, injective and compatible with change of coefficients,
by the affine point description of the group.

Over $K[\varepsilon]/(\varepsilon^2)$, tensor induction writes every
element as $1\otimes a+\varepsilon\otimes b$. For a tangent point the
reduction is the identity, so $a=1$. The square-zero formula
`CentralSimple.reducedNorm_one_add_smul_of_sq_zero` gives

$$
\operatorname{Nrd}(1+\varepsilon\otimes b)
=1+\varepsilon\operatorname{Trd}(b).
$$

Thus $b$ has reduced trace zero. Conversely every such $b$ gives a
unit of norm one reducing to the identity, hence a tangent point.
To recover the coefficient of a nonzero tensor factor $t$, the proof
applies a linear functional taking $t$ to $1$. This gives uniqueness
for $t=\varepsilon$. Multiplication of tangent points adds the
coefficients because $\varepsilon^2=0$, and scaling $\varepsilon$
scales the coefficient. This proves the claimed linear equivalence.

For the bracket, choose square-zero directions $\delta,\tau$ with
$\tau\delta\ne0$ in the dual numbers over the dual numbers of $K$.
Write $a=e(y)$ and $b=e(x)$. By naturality and
`Lie.commutator_dualLift`, the tensors
$Y=1+\delta\otimes a$ and $X=1+\tau\otimes b$ satisfy

$$
Y(1+\tau\delta\otimes e([x,y]))X=XY.
$$

`Lie.one_add_smul_commutator` gives the same identity with $ba-ab$
in place of $e([x,y])$. Cancel the two units, then recover the
coefficient of $\tau\delta$ as above. This proves the bracket formula
without any division by the degree of $A$.
