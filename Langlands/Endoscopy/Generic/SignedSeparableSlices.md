# Signed regular slices over a separable characteristic polynomial

Use the signed matrix coordinates of `SignedPowerSlicesStatement`. Thus
$E/F$ is a finite normed extension in the characteristic zero local field
setting of the statement, $i$ identifies $T$ with the signed skew space of
size $n+1$, and $H$ acts by the fixed group of the corresponding twist.
Use the exponential chart $e$, the lower unit shift $i(z)$ and signed germ
data with distinguished regular label $r_0$ as there.

`SignedSeparableSlicesStatement` gives the following choices.

* There are scalars $u_j\ne 0$ and degrees $k_j\le n$ with
  $\sum_j2k_j=\Gamma.\mathrm{dim}$. The continuous family $C_y$ has
  columns represented by $u_j i(y)^{k_j}$. The weighted field traces in
  degrees $k_j+1$ have the same fibers as the characteristic polynomial
  on the entire skew space. At every $y$ with separable characteristic
  polynomial the columns form a basis of the skew centralizer.
* There are regular orbit terms $N_r$ realizing the regular distributions,
  with pairwise distinct orbits and $x_{r_0}=z$, where $x_r$ is the point
  of $N_r$. Each $x_r$ returns to itself under a suitable group action
  followed by any prescribed nonzero square dilation. The frame property
  holds in a neighborhood of each $x_r$.
* Given a Borel Haar measure on the frame coordinates there are positive
  frame masses $c_r$ at the regular points. Take $v$ with $i(v)$ of
  separable characteristic polynomial. Assume the orbits of the row
  points $X_j$ are distinct and their union is exactly the inverse image
  under $i$ of the $\mathrm{GL}_{n+1}(E)$-conjugacy class of $i(v)$.
  The row terms have positive frame masses $a_j$. For any $s\in F^\times$
  of norm less than one, impose
  $$w_j=\Delta_r a_j/c_r$$
  whenever $x_r$ belongs to the closure of the union over $k\ge 0$ of
  $(s^2)^k H X_j$. Then the weighted traces are continuous and invariant,
  and the row with weights $w$ has `RegularSlices` with coefficients
  $\Delta$ for $\Gamma$ and $s$.

The reduction uses polynomial evaluation on cyclic matrices and Newton’s
identities. On a separable fiber the characteristic polynomial determines
the ambient conjugacy class by the cyclic basis theorem. The decomposition
of its skew part into rational $H$-orbits and the incident weight relations
remain inputs.
