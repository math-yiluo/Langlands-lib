# Restricting a stable row to a lattice

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.1.2(i), pp. 315–317, compare the stable logarithmic coefficient for $G$
with that for $G_J$. The latter uses the roots whose scaled restrictions lie
in the lattice of the class $J$ (II.3.1 and II.3.3). `StableRestriction` is
the comparison data for this argument in the coordinates of `StableRow`.
The two rows use a common fibre, stable kernel, split coordinates and
denominator. `R` is the original row and `T` the restricted row.

The class has a basis in the original row and the two ranks agree. Each
original orbital generator is a generator of the restricted row with the same
weights on bases of this class. `logs` and `ann` supply the two inclusions
needed for `map`, which includes the space of logarithmic germs and projects
the induction quotient. These are the inputs for the ordinary comparison of
II.3.3(i), pp. 282–283.

`rootsAt` gives the roots at a parameter, with `none` denoting the identity.
`active` selects elliptic parameters carrying the class, as in the sum (1)
on p. 315. The parameter projection preserves the identity. At active
parameters the projected datum is elliptic and its root set is the restriction
to the lattice. This last hypothesis expresses the common root identification
in (4) on p. 316. It gives membership of the class for the projected datum.

In common commutative group coordinates `P` and `Q` give the original and
restricted fixed centers. At the identity these are $Z$ and $Z_J$. The index
$[Z_J:Z]$ is finite, expressed by its nonzero relative index. The inclusions
and the identification of the matrix indices with the center indices are
required on the summation sets. `ClassFibres` gives representatives modulo
$Z$ upstairs and representatives modulo $Z_J$ downstairs. Projecting an
upstairs representative preserves its coset modulo $Z_J$. Upstairs
representatives are distinct modulo $Z$, and the fibre above each contributing
downstairs representative $b$ represents every $bz$ for $z\in Z_J$ modulo
$Z$. In particular, completeness accounts for all lifts needed when changing
the summation set on p. 317.

`factor` is the reciprocal index of the center at a parameter in the center
at its projection. `Smaller` gives the induction comparison only for the
nonidentity terms, in the common ordinary induction quotient. The rows use
the recursive coefficients of II.3.5, pp. 285–286. The construction and
identification of the actual groups, centers, representatives and projected
smaller rows are required to apply these data to the untwisted group.
