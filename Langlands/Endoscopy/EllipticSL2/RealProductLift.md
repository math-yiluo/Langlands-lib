# Lifted interpolation on a finite product

For each coordinate $i$ choose a `Cone.Presentation` of the torus tests, as defined in `RealConeLift`. Write $D_i$ for this presentation and $W(y)=\prod_i D_i.\mathrm{weight}(y_i)$ for the unit attached to a tuple of lifts. `transport` changes all test coordinates at once. By `read_transport`, evaluation of a transported test at $y$ is evaluation at its projected tuple multiplied by $W(y)$.

## Rows and evaluation distributions

Suppose the sampled tuples $r\in S$ have lifts $\sigma(r)$ and the prescribed evaluation tuples $z_j$ have lifts $b_j$. Let $E(f,r)$ be the source rows in ordinary coordinates. Suppose the lifted source rows are $O(f,r)=E(f,r)W(\sigma(r))$. Pair these with lifted evaluation on target tests by `liftedRows`. In `liftedValues` prescribe a source functional $B$ and a sum of evaluations at $b_j$ with coefficients $c_j$.

`lifted_iff` identifies simultaneous finite interpolation of the latter data with interpolation in ordinary coordinates with the same $B$ and target coefficients $c_j W(b_j)$. The proof uses `interpolates_equiv_iff` to transport the tests and `interpolates_mul_units_iff` to cancel the row units. The endpoint weights enter inside the sum, separately for every tuple. This argument is algebraic and allows repeated projected evaluation points.

## Jordan coefficients

For distinct central tuples in a product of real nonsplit tori and samples regular in every coordinate, `lifted_orbital_iff` specializes $E$ to the product of regular transfer sums and $B$ to the measured Jordan orbital sum of `RealProductOrbits`. Its coefficient at tuple $j$ and sign pattern $e$ must be

$$c_j W(b_j)\prod_i\frac{e_i K_i}{s_{ji e_i}},$$

where $K_i$ is the ordinary central transfer factor `Cone.factor` and $s_{ji e_i}$ is the chart mass of the corresponding quotient measure. These identities and $z_j\in\overline S$ whenever $c_j\ne0$ are necessary and sufficient. This follows from `orbital_iff` because multiplication by the endpoint units preserves the support of the target coefficients.
