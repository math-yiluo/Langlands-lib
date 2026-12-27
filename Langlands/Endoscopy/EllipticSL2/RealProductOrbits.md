# Singular coefficients of products of real elliptic transfers

Let $I$ be a finite set of coordinates with real nonsquare parameters $d_i$. Choose a finite family of distinct tuples $z_j\in\prod_i T_{d_i}$ with every imaginary coordinate zero. Write $x_{ji}=\operatorname{Re}(z_{ji})$, so $x_{ji}^2=1$. For each $j,i$ and each sign $e=\pm1$, choose a `JordanMeasure` on the quotient for the matrix with both diagonals $x_{ji}$, upper right entry $e$ and lower left entry zero. Denote its orbital integral by $O_{jie}$ and its chart mass by $s_{jie}$. In Lean the sign label is Boolean, with `true` denoting $+1$.

For arbitrary coefficients $p(j,b)$ indexed by a tuple and a pattern of signs $b$, `orbitalSum` on a pure tensor of group tests is

$$D_p(f)=\sum_j\sum_b p(j,b)\prod_i O_{ji b_i}(f_i).$$

The target distribution on pure tensors of torus tests is $\sum_j c_j\prod_i g_i(z_{ji})$. At each coordinate fix an ambient Haar measure $\mu_i$, a torus measure $dt_i$, the scalar $L_i$ and the pinning parameter $t_i$. Write $K_i$ for `Cone.factor` with these arguments.

## Interpolation criterion

Let $S$ be any set of tuples all of whose imaginary coordinates are nonzero. Use the products of `regularTransfer` at these tuples on the group side and evaluation products at the same tuples on the torus side. `orbital_iff` proves that a common finite linear combination of rows can recover the prescribed values on any given finite list of tests on both sides exactly when

$$p(j,b)=c_j\prod_i \frac{b_i K_i}{s_{ji b_i}}\quad\text{for all }j,b,\qquad
c_j\ne0\ \Longrightarrow\ z_j\in\overline S.$$

The sampling set may correlate the coordinates. The conditions concern joint closure. No nonvanishing hypothesis on the factors $K_i$ is needed.

## Proof

`orbitalSum_injective` isolates any one coefficient by taking one test per coordinate from `exists_isolating` in `RealConeTests`. Distinct central tuples differ in a real coordinate, and distinct sign patterns differ at some coordinate. Thus all other products vanish, while the selected product is a product of nonzero chart masses by `JordanMeasure.orbit_eq` and `scale_ne_zero`.

`orbitalSum_weights` expands a product of local signed differences by `Fintype.prod_sum`, using `signed_orbits` for each coordinate. `transfer_distribution` identifies this expansion with the target distribution on transferred tests by `testTransfer_central`. On the sampled tuples `testTransfer_regular` gives equality with the prescribed regular rows. Apply `paired_iff` from `RealProductRows` and use injectivity to recover the displayed coefficients.
