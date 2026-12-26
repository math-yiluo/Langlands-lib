# Cutoffs and local tests for measured Lie orbital rows

`OrbitalBoundsStatement` gives a criterion for `RowBounds` and
`RowPatches` in `Generic.RowFourier`. This is a derived step toward the
Lie algebra Fourier transfer in AGIKMS, *Local Intertwining Relations
and Co-tempered A-packets of Classical Groups*, Appendix D.3,
pp. 184–185.

Let \(P,Q\) be Lie kernels for two affine group schemes locally of
finite type over a nonarchimedean local field of characteristic zero.
Assume `Q.IsKernel`. Use finite weighted sums \(X_i,R_i\) of their
normalized orbital integrals, with a common index set \(I\). Write
\(A_i,B_i\) for the distributions in coordinates on \(Y,Z\), obtained
by pulling tests back by a homeomorphism on the source and an additive
homeomorphism on the target. Fix \(p:\Omega\to I\) and a measure
\(m\) on the topological parameter space \(\Omega\).

The hypotheses are as follows.

* `X.AdmitsCutoffs R` bounds the two families of orbits on a set of
  indices containing every source orbit meeting a given compact set.
  A clopen set on the target selects these indices along entire orbits.
* The individual normalized target orbital integrals satisfy Howe
  finiteness on every bounded family. For each open additive subgroup,
  the restrictions to tests invariant by that subgroup span a finite
  dimensional space.
* `OrbitalParameters R p` requires a regular representative in each
  target row indexed by \(p(w)\). A map \(r:\Omega\to T\) induces
  the topology on \(\Omega\). A function on the target Lie algebra
  takes the value \(r(w)\) on every orbit in that row and is continuous
  at every point of these orbits.
* For the chosen Cartan representatives, whenever the Cartan sum of
  \(v\mapsto J_Q(v,f)c\) converges absolutely with value \(s\), we
  have \(s=\int cR_{p(w)}(f)\,dm(w)\). This holds by hypothesis for
  every test and complex constant.

Then the row families in coordinates admit clopen cutoffs with Howe
finiteness on the selected target rows. Also, given a compact source
support bound, there is one compact target support bound with the
following property. At every parameter detected by a source test
within the given bound, each parameter neighbourhood admits a target
test within the target bound whose row values vanish off the
neighbourhood and have nonzero integral.
