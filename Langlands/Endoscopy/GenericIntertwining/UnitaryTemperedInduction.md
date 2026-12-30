# Tempered induction below a degree bound for quasi-split unitary groups

`QuasiSplitUnitary.TemperedInductionBelow` expresses a local classification
hypothesis for a fixed quadratic extension \(E/F\) of p-adic fields. The
parity label `b` gives degrees `SplitBC.size b m`, equal to \(2m\) or
\(2m+1\). Each assertion concerns a degree strictly less than `N`.
Use the same packet system `L` throughout, with fixed identifications
`eL` of the groups in its packet tables with the matrix groups.

## Standard restriction and induction

`IsTemperedOccurrence` matches an actual representation \(\sigma\) with a
packet occurrence through `eL`. The quadratic character `q` has kernel
`weilSubgroup F E'` for the intermediate field `E'` in the common closure.
A tempered representative of the packet parameter gives \(\phi_0\) on
this subgroup after setting the Arthur coordinate to one. The uniqueness
clause compares the resulting standard L-classes for every two occurrences
of \(\sigma\).

The second clause asks that \(\sigma\) be discrete modulo the center or
embed in a normalized smooth induction for a proper standard Levi. The
latter case requires `IsTemperedLeviParameter` for the inducing factors.
The GL blocks are over \(E\) and have tempered parameters read through
`intermediateWeilOf F E E' κ`, with `κ` identifying the intermediate field
with \(E\) over \(F\). The residual unitary packet member is discrete modulo
the center. Its degree is smaller by twice the last cut, so the parity
is unchanged.

`IsStandardBlockSum` requires a single simultaneous change of basis from
\(\phi_0\) to the block diagonal representation over all distinct restricted
standard weights. The spaces specified by `IsTemperedLeviParameter` are
the GL parameters, their conjugate duals, and the standard restriction for
the residual group at weight zero. If that group has degree zero, its
summand has dimension zero. No relation between intertwining integrals is
part of this definition.

## Origin

C. P. Mok, *Endoscopic classification of representations of quasi-split
unitary groups*, arXiv:1206.0882v5, §2.2, pp. 11–13, describes restriction to
the extension. The Levi decomposition in (3.3.1)–(3.3.2), p. 50, and the
dual Levi embedding on p. 53 explain the block sum. The description of
non-square-integrable tempered packets by constituents of induction in
§7.6, pp. 212–213, and the disjointness in Corollary 7.8.6, p. 223,
motivate the two clauses. The module defines the needed hypothesis on
the concrete groups and does not prove a classification theorem.
