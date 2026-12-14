# The covering discrete trace for every finite word

`kpDiscreteWordOperator` forms a product of local operators in the order of a
list. Each letter specifies a place, a test index and a Boolean selecting the
test or its adjoint. `kpDiscreteWordScalar` reads the corresponding standard
coordinate of `kpLocalSphericalParameter`, with conjugation when the adjoint
is selected. The parameters depend only on the subspace and the original local
test data.

Suppose $T$ is trace class on the KP automorphic Hilbert space, with genuine
discrete range fixed by all the indicated local levels. Let $B$ be an orthogonal
irreducible decomposition of the discrete part. At every place suppose there is
an irreducible admissible isotypic realization of each genuine summand, with
level-fixed space of dimension one whenever it is nonzero. Assume also the
local analytic hypotheses in `kpDiscreteWordTrace`, including orbit continuity
and inversion-invariant Haar measures. The initial local test is the corner
unit and the final one is invertible.

For every word $l$ with operator $Y_l$ the theorem gives the absolutely
convergent sum

$$
\operatorname{tr}(Y_l T)=\sum_X b_T(X)\prod_{a\in l} z(X,a),
$$

with $b_T$ the compression traces `kpDiscreteTraceWeight` and $z$ the word
scalars. Each unconjugated coordinate on the support of $b_T$ is bounded in
absolute value by the integral of the absolute value of its test.

The proof first shows that a nonzero compression trace supplies a nonzero
projected vector $P_X T x$ fixed at every level, by equivariance of $P_X$.
An ambient fixed vector forces a nonzero fixed space in the smooth model,
so the dimension hypothesis gives a line. The genuine summand supplies a
positive invariant form on its irreducible local model by `genuine_of_kpIsotypic`.
Now `kpLocalSphericalParameter_letters` gives the bound and both scalar actions.
For the trace computation, apply `hasSum_kpDiscreteTraceWeight_mul_heckeProduct`
with the family indexed by letters. That theorem supplies the needed common
fixed-vector condition at each application of the scalar formula. The same
coefficients and local parameters therefore work for every list, including
the empty list and lists with repeated places.
