# Numerical tests on signed semisimple rows

`SignedFrameChecksStatement` concerns finitely many orbital rows $R_j$
with coefficients $a_j$ for a signed matrix group over a nonarchimedean
local field $F$ of characteristic zero. The matrix entries are in a finite
extension $E$ with involution $\sigma$. The group $H$ embeds onto the fixed
points of `glTwist` and has two-sided Haar measure $\nu$. The space $T$
embeds linearly onto the skew matrices for `signedAdjoint`, with $H$ acting
by conjugation. Both embeddings respect the subspace topologies. The
chart $e$ realizes the exponential near zero, $\beta$ is the nondegenerate
signed trace form, $d(x)$ is commutation with $x$, and $\psi$ is a unitary
additive character of $F$.

For a term $A_w$ with index $w=(j,k)$, write $x_w$ for its point and
$p_w$ for its orbit. Assume the matrix of every $x_w$ is annihilated by
some separable polynomial over $F$. This allows repeated roots of its
characteristic polynomial. Then every $p_w$ is closed and every $A_w$
admits a positive real coefficient in `SelfDualMass` for $\psi,\beta,e,d(x_w)$.
For any nonzero complex coefficients $r_w$ satisfying these same mass
conditions, `RowChecks R a` is equivalent to the equations
$$
\sum_{w=(j,k)\, :\,p_w=p_v} a_j\, A_w.\mathrm{weight}/r_w=0
\quad\text{for every }v.
$$

This internal criterion combines closedness for separable annihilators
with conjugation of centralizer charts and the self-dual normalization
of stabilizer measures. It reduces the indicator conditions to finite sums
and leaves the evaluation of those sums to the particular family of rows.
