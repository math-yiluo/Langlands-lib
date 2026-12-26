# Reindexing ordinary Weyl integrals by Cartan charts

`CartanDisintegrationStatement` gives sufficient conditions for the
change of variables `WeylRows.Disintegration` in the Lie algebra Fourier
comparison. This is a derived step for AGIKMS, *Local Intertwining
Relations and Co-tempered A-packets of Classical Groups*, Appendix D.3,
pp. 184–185.

Let \(G,H\) be affine group schemes locally of finite type over a
nonarchimedean local field of characteristic zero. Fix an extension \(K\)
for the stable classes, ordinary data \(D\), and Lie kernels \(P,Q\) for
the same character, both satisfying `IsKernel`. Choose Cartan systems
\(C,E\), transversals \(V\) of the reverse fibres with their stable
classes, a measured topological space of parameters with measurable open
sets, and a map \(p\) to ordinary rows. The target element of \(p(w)\)
must be regular and continuous in \(w\).

For each Cartan system take a `CartanCover` using its self-dual Cartan
measures and the common parameter measure. Assume the following.

* For each test the normalized orbital integral is bounded on the regular
  part of each Cartan (`CartanBound`).
* On each branch and compact part of its Cartan the associated parameters
  have regular representatives of their stable classes in a single compact
  subset of the target Lie algebra (`BoundedCharts`).
* For any rationally invariant complex function, the weighted sum of the
  lifted values with reciprocal Weyl orders agrees almost everywhere with
  the corresponding ordinary row sum (`CountsOrbits`). This uses transfer
  weights on the source and unit weights on the target.
* For any complex function constant on regular stable classes, pull its
  parameter values back with the branch weights. On the source Cartans
  this gives almost everywhere at regular points the reverse sum of these
  values with the transfer factors divided by the numbers of rational
  classes in their stable classes (`reverseWeight`). On the target Cartans
  it gives the original function almost everywhere.

Then for each `RegularWeight` the two Weyl sums in `Disintegration` equal
the corresponding integrals of the weight times the ordinary row values
on the common parameter space, and both parameter integrands are integrable.
The hypotheses on branch maps and finite multiplicities concern geometry
and measures. Constructing such charts for a particular datum is separate.
