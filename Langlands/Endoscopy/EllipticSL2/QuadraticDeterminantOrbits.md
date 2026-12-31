# The mixed regular transfer row as a product of orbital differences

The signed sum in `QuadraticDeterminantSums` uses the difference of the two local orbit values. This module compares that convention with `Mixed.groupRows` for regular rational points of the quadratic norm-one torus. At each place the order is the embedded representative first and the representative scaled by a non-norm second.

For a regular element $z$ and a splitting parameter $t$, `leading` is the complex unit with value
$$\operatorname{normWeight}_d(t)\operatorname{baseFactor}(v,L,z).$$
Here $v$ denotes the absolute value. The proof uses the square of the norm weight and identifies the base factor with the factor on the embedded representative. `factor_ne_zero_iff` gives nonvanishing under `LocalClasses`, characteristic zero and $L\ne0$.

* At a real place `realOrbits` uses the group integral divided by the real mass of the torus for the given measures. The scaled representative uses $-1$. `real_difference` expands `regularTransfer` at a regular point, uses the two class signs in `orbitRep_sign`, and extracts `realLeading` with $L=\operatorname{realLambda}(a)$. The identity is algebraic in the displayed integrals and does not require Haar hypotheses on these real measures.
* At a finite place `finiteOrbits` uses the quotient measures and non-norm supplied by `FiniteSheets.Orbits` for the normalization $N$. In `finite_difference` the ordinary sheet of `Sheet.orbital_eq_read` computes the local transfer using those compatible measures. Applying `orbitSum_factor` gives the difference times `finiteLeading` for the residue-normalized absolute value, the local additive character and $N.t$.

Take a finite family of distinct real places and a finite set of finite places, all with nonsquare local radicands. `places` uses the same local non-norms as the orbit representatives to select determinant coordinates when the global radicand is nonsquare. For a rational row $v$ in the specified finite window, every localization is regular. `orbits` collects the real and finite pairs, and `multiplier` takes the product of the local units. For each pure source $y$, `groupRows_eq` gives
$$\operatorname{Mixed.groupRows}(y,v)=\operatorname{multiplier}(v)\prod_i\big(O_i(y,v,0)-O_i(y,v,1)\big).$$
The proof separates the product over the disjoint union of places and uses the two local identities. The multiplier is independent of the source test. This formula concerns selected local tests and makes no assertion that an adelic orbital integral factors.
