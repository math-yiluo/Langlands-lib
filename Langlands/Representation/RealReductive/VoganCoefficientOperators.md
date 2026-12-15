# Common differential operators on fine coefficients

Write $K$ for the maximal compact group of the theta-stable Levi and $D_\mu$
for the compact differential of a type $\mu$. The map `rightCoefficient` sends
$x$ to the function $f_x(k)=l(\mu(k)x)$ for a fixed linear functional $l$.
Given theta-stable data, `HasThetaStableData.coefficient_operators` constructs
a real-linear family $Y\mapsto T_Y$ of bounded complex-linear operators on
$C(K,\mathbb C)$ satisfying
$$
f_{D_\mu(Y)x}=T_Y f_x
$$
for all fine types, all nonzero inducing-character vectors $x$ and all $l$.
The construction combines the compact spanning theorem with the quarter-turn
identity to obtain simultaneous control of these coefficients.

For reduced-root generators the half-difference of right translations works
on every vector. Consequently the commutator of two such operators works on
the bracket of the generators. In the zero restricted weight space, compact
vectors commute with the split part, so their one-parameter groups land in the
zero Levi by minimality. On a character vector the differential is scalar,
with scalar given by the derivative of the character on this path. To see
that derivative exists, apply a functional taking value one on the vector and
differentiate the corresponding coefficient. Finally select a basis from the
spanning set and extend the assigned operators linearly. The identity on all
compact directions follows by linearity of both sides.
