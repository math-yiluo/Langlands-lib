# Trace pairings and character germs on bilinear isometry groups

In the comparison of regular coefficients in AGIKMS, Appendix D.4,
pp. 188–189, both the choice of pairing and the choice of orbital
measures matter. `ClassicalGermSlicesStatement` specializes the derived
compatibility result `RationalGermSlices` to the defining representations
of three families of group schemes. It supplies the coordinates, charts
and pairings for that calculation.

Let \(F\) be a nonarchimedean local field of characteristic zero with a
complete ultrametric norm, and let \(K\) be an algebraic closure over
which stable conjugacy is taken. Use the following matrix models, predicates
on the Lie algebra and dimensions.

* For the split symplectic and odd special orthogonal groups of rank
  \(n\), use `SplitBC.gram` and the determinant-one condition in the
  orthogonal case. Require \(X^l=0\) precisely for \(l\) at least the
  matrix size, and use dimension \(2n^2\).
* For the special orthogonal group of `EvenOrthogonal.gram` with
  \(m\) hyperbolic pairs and parameter \(d\in F^\times\), require
  nilpotence and \(X^{2m}\ne0\), and use dimension \(2m(m+1)\).

For each defining representation \(\rho\) the group scheme is affine
and locally of finite type over \(F\). `ClassicalGermSlices` gives a
topological group isomorphism \(b\) on rational points and a continuous
linear equivalence \(L\) on the rational Lie algebra. Their matrix
entries come from \(\rho\) and its differential. They intertwine the
adjoint actions. There exists a rational exponential chart at zero
mapping zero to one and satisfying `ConjugacyChart`.

For every \(c\in F^\times\) there is a symmetric nondegenerate invariant
pairing \(B(y,z)=c\,\mathrm{tr}(Ly\,Lz)\). Every rational exponential
chart \(u\) at zero transports to a matrix chart \(e\) with
\(b\circ u=e\circ L\) and corresponding source sets. On its source
\(e\) is given by the matrix exponential, with \(e(0)=1\).

The conclusion `RationalGermSlices` for these data retains its topology,
measure and germ hypotheses. In particular, given a character expansion
with square homogeneity, the specified dimension and an orbit fiber with
representatives as above, one normalization gives both the stable row
slices and the conditional Whittaker calculation. The slices apply to
kernels with the resulting Haar measure and pairing. The Whittaker
calculation uses matching characters, the rank condition and a polar
filtration. Identifying the coefficient with the indicator of a nonzero
Whittaker space also requires the stated multiplicity bound.
