# Integration of strict coefficient bounds on the Cartan lattice

A common Iwahori factorization makes compression by weakly contracting
lattice elements multiplicative (`compressedNaturalLattice`). For a fixed
vector and fixed functional, the coefficient of an uncompressed element
equals the coefficient of its compression. Thus strict local spectra of
the compressed generators, scaled by fixed nonzero scalars, give
geometric coefficient bounds whose squared radii, multiplied by the
squared norms of the scalars, are strictly below one
(`exists_weighted_coefficient_bound_of_compression`). In the application
the scalars are the inverse half moduli and their squared norms are the
volume weights.

The square-integrability step (`cartanLatticeSquareIntegrable_of_smooth`)
is stated for a smooth complex representation of a topological group
\(G\) and a specified Borel Haar measure on \(G/Z(G)\). It takes a
smooth unitary scalar action of the centre. The central character acts by
scalars of absolute value one, so each coefficient norm descends to the
central quotient. The square-integrability predicate
`IsSquareIntegrableModuloCenter` requires such a character and \(L^2\)
membership of every descended smooth-dual coefficient norm, and the
supplied action is the witness. The theorem assumes:

- a cover of \(G\) by the sets \(K\,\tau(d)\,t\,K\,Z(G)\) for a
  subgroup \(K\), a map \(\tau\) from tuples \(d\) of natural numbers
  to \(G\), and finitely many translates \(t\);
- a product bound \(D \prod_i w_i^{d_i}\) on the measures of the images
  of the double cosets \(K\,\tau(d)\,t\,K\) in the quotient, with
  nonnegative weights \(w_i\);
- for every smooth-dual functional and vector, a product bound
  \(C \prod_i a_i^{d_i}\) on the coefficients at
  \(k_1\,\tau(d)\,t\,k_2\), uniform over \(k_1, k_2 \in K\) and the
  translates, with \(a_i \ge 0\) and \(a_i^2 w_i < 1\) for each \(i\).

The subgroup need not be compact or open here; compact open subgroups occur
in the covered application. The images of the cells cover the central
quotient. The finite union over residual translates multiplies the volume
bound by a constant. Continuity gives measurability of the coefficient
norm for each smooth coefficient. The finite lattice estimate then sums
the squared coefficient bounds against the volume bounds.

This is the lattice integration part of the sufficient direction in
Ban and Jantzen, Theorem 3.4 (printed p. 326), and uses the finite
lattice summation `finiteLatticeCellL2`, as does `cartanLatticeL2`.
