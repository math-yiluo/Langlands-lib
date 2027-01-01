# A common tame field for a chart and a point

The orbit comparison in `FacetTameOrbitLatticeStatement` uses a translated
split Lie filtration. Once a translating point fixed over the tame field is
available, one needs a single finite extension that supports both the chart
and that point. `Chart.exists_tamePointField` gives the field and embedding
of `FacetTameSplitFieldStatement` together with a rational section whose
geometric image is the specified point.

Let \(K=F^{\mathrm{sep}}\), let \(M\) realize the given transport, and take
\(g\in M.G(K)\) fixed by the subgroup fixing the tame field pointwise.
The proof of `Chart.exists_kummerField_fixes_point` adapts the compactness
argument of `Chart.exists_kummerField_rationalOver`. The stabilizer of \(g\)
in \(\operatorname{Gal}(K/F)\) contains the fixing subgroup of a finite
intermediate field by `LeviCoverIndexProof.exists_finite_fixing`, hence is
open. Its compact complement misses the intersection of the closed fixing
subgroups of all Kummer stages by `TameFrame.fixes_tameField`. These subgroups
are directed downwards by taking the product of two indices. Thus the
complement already misses one such subgroup, which therefore fixes \(g\).

Take the product of this index and the index for the chart given by
`Chart.exists_kummerField_rationalOver`. The new Kummer field \(E\) contains
both stages. The chart rationality formulas restrict to the fixing subgroup
of \(E\). By `GeometricLie.exists_towerPoint_of_fixed`, \(g\) comes from
a rational section over \(E\). Its geometric image is computed by converting
the section to an affine point, using the base change equivalence and then
applying \(E\hookrightarrow K\). Finally, equip the finite Galois extension
\(E/F\) with the spectral valuation. `kummer_exists_ramificationIndex_dvd`
shows that its ramification index divides the product index, which is prime
to the residue characteristic by the defining property of a tame index.
