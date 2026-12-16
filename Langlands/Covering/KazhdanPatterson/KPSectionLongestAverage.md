# Isolating the longest cell by spherical averages

Let $M$ be a `CoverSphericalModel` in rank $m+1$ with an order-one
uniformizer, satisfying `HasSphericalRecursion`. Choose for every normalized
dominant weight $b$ a normal finite-index subgroup $U_b$ of the integral
group contained in the Cartan stabilizer of $b$. Write $J_w(b,z)$ for
`M.permAverage b (U b) z w`, with the lattice character $z$ having the
prescribed scalar value. Write $z_i=z(e_i)$, let $q$ be the residue
cardinality and put $w_0(i)=m-i$.

`Longest.average` combines the $J_w$ using the coefficients and weights of
\[
  X^\lambda\prod_{a<b}(X_{w_0(b)}-z_a),\qquad
  \lambda_i=(m-i)\binom{m+1}{2}.
\]
Each subset of pairs selects the variable term in those factors and the
constant term in the rest. The shift makes all resulting weights dominant,
since any coordinate increases by at most the number of pairs, and the last
coordinate stays zero. The permutation argument $p$ of `average` replaces
$z_i$ by $z_{p(i)}$ in $J_w$ while keeping the coefficients fixed.

`average_eq` gives the formula at $p=1$. The value is zero for $w\ne w_0$,
and at $w_0$ it is
\[
  (z\circ w_0)(\lambda)\prod_{a<b}(qz_b-z_a).
\]
Here the composition denotes the lattice character with reversed coordinates.
This is nonzero if the norms $|z_i|$ are nondecreasing, by $q>1$ and the
nonzero coordinates (`average_rev_ne_zero`). Equal coordinates are allowed.

The polynomial is an internal construction to turn the recursion into
an identity supported at a single permutation. More generally, under
$\ell(w^{-1})\le\ell(w_0p)$ the value is the common reversed monomial times
`Longest.value` of `KPSectionLongestPolynomial`. At $w=1$ the identity
average gives monomial evaluation. Expanding the product then gives
`Longest.mask`, supported at $p=w_0$. Induct on the length of $w^{-1}$.
For an adjacent left descent $s=(i,j)$, linearity gives
\[
 (z_{p(j)}-z_{p(i)})A(p,w)=(qz_{p(j)}-z_{p(i)})A(ps,sw)
     -(q-1)z_{p(j)}A(p,sw).
\]
The right side is known by induction, and `value_step` supplies this very
identity for the proposed formula. Cancel the left factor when possible.
At equality of the two coordinates multiply $z$ by `rootPerturb` in the two
positions $p(i),p(j)$. It preserves the scalar value and separates the two
coordinates for positive perturbation. Both finite expressions are continuous
in the perturbation, so passage to zero proves the remaining case.
