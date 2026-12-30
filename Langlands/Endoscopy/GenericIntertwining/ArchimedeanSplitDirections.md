# Separation of positive coroot directions on the full split centre

`ReadsRoots.positiveRay` sends a weight to the normalized ray of its
root functional. The formula is total and `ray_injective` concerns its
restriction to positive weights.

Let \(L\) be a standard classical Levi with the full lattice as split
centre. Suppose `ReadsRoots L H` holds for a map from the lattice to
the split part of a real reductive parabolic pair \(S\), and
\(H(L.\mathrm{level})\) is the regular element of \(S\).
`ReadsRoots.ray_injective` says that two weights in `positiveWeights L`
giving the same normalized root direction are equal.

For each positive coroot \(x\) choose a lattice vector \(y\) with
\[
  0 < x\cdot y,\qquad z\cdot y\leq x\cdot y
   \quad\text{for every positive coroot }z.
\]
For \(e_i\pm e_j\) take \(y=x\). For \(2e_i\) take \(y=e_i\).
In both cases \(x\cdot y=2\), the upper bound for all four coroot
shapes when the coordinates of \(y\) lie in \([-1,1]\). For \(e_i\)
take \(y=e_i\). This case occurs in the symplectic family where every
coroot has \(i\)-th coordinate at most one. These cases use
`Coroot.positive_iff`. The full centre permits all these test vectors.

If the restrictions \(\beta,\gamma\) give a common direction \(\delta\),
`ReadsRoots.levelDegree_ray` gives
\(\beta(y)=d_\beta\delta(H(y))\) and
\(\gamma(y)=d_\gamma\delta(H(y))\). Testing at the maximizing vector
for \(\beta\) gives \(\delta(H(y))>0\) and \(d_\gamma\leq d_\beta\).
Interchanging the weights gives equality of degrees. Applying the same
evaluation identities to every lattice vector proves equality of weights.

For a `PinnedPath` with simultaneous weight and folded paths `H`, full
source split centre and any nonzero field scale, `grading_fibre` applies
this separation to every weight of `H.P.P₁`. The starting sign condition
forces all members of its direction fibre to be positive. Thus the
fibre consists just of that weight. `grading_singleton` evaluates the
graded spectrum in its direction as the singleton list with the given
degree and block, for any assignment of blocks to weights.
