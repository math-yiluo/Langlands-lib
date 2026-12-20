# Building the germ comparison from orbital data

`GermGeometryStatement` is a sufficient criterion for the comparison
used in the nonarchimedean argument of AGIKMS (arXiv:2410.13504v3),
Appendix D.3, pp. 183–185. It combines the orbit hypotheses for the
character expansion with the hypotheses of `OrbitalTransferStatement`.

Fix two germ models \(A,B\) over the same field and additive character,
with continuous actions commuting with scalar multiplication. The groups
are locally compact, σ-compact, Hausdorff nonarchimedean groups with the
measures in the statement. `GermModel.OrbitFiber` requires a continuous
invariant map to a finite power of the field. The fiber over the image
of zero is precisely the union of the regular and lower orbits in the
expansion. Regular orbits are relatively open there, distinct from each
other and disjoint from the lower orbits. All the distributions are
compatible stabilizer quotient integrals.

For one source orbit and every target orbit, `GermModel.Lattices` requires
the Whittaker lattice tests and multiplicity at most one for each
representation. The Weil data must satisfy the Kottwitz condition, and
the factor at the chosen source orbit must have the specified normalized
value. For two families of weighted orbital rows the assumptions include

* the finite coset volume and Fourier integral conditions,
* equal codimension of the regular terms and local passage from orbital
  matching in the charts to the given group matching relation,
* a contracting square dilation, a common ray of the rows, and the
  regular slice calculations with source weights \(\Delta\) and target
  weights one.

Under these hypotheses the regular terms on each side have invariant
orbital measures. There exists a `GermComparison` with the given models,
chosen source orbit, Weil data, weights and Lie algebra row matching.
It uses \(t_n=(c^2)^n\) for the chart parameters. The equalities for the
Weil data and matching relation are heterogeneous because their types
depend on the model fields. This criterion leaves the local calculations
and the existence of the germ expansions as inputs.
