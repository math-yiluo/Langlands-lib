# Supported transposition for smooth matching

Mœglin–Waldspurger, vol. 1, I.5.6–7, pp. 133–135, use stable distributions
on auxiliary test quotients with support prescribed downstairs and the dual
Haar line of the group downstairs. The following construction implements the
transpose for a single smooth matching problem and geometric conjugacy
supports. It makes no identification of these supports with individual
classes for the finer stable relation (st1).

Fix `U` and `D : SmoothProblem.Data U`, including the neutral source measures,
existence of matches, density of norm rows and continuity of the stable
orbital values in the regular index. Take a finite family $p_i$ of geometric
source points with closed twisted orbits. Use the rational semisimple points
in their geometric classes on the source and the rational semisimple points
corresponding to them under the norm datum on the target. In each case the
support on all points is read on semisimple parts. The family can be empty
or contain repetitions.

`comp_mem` applies `GeometricNorm.comp_mem` to `D.transfer` and `D.isTransfer`.
The source and auxiliary data supply reductivity and finite geometric outer
order. `geometricRepresentatives` supplies the finite rational orbit covers,
including at singular points. Thus the transpose already has the finite
rational orbit support required by `sourceOver`. `transferGeom` specializes
`GeometricNorm.transferGeom` with these inputs, and `transferGeom_pairing`
expresses duality with `Parameters.measuredTests D.transfer` including
both measure factors.

`targetEquiv` uses `GeometricNorm.targetClasses` and `TraceClasses.iUnion`
to apply `TraceClasses.stableEquiv` on the whole target union. Its forward
map is precomposition with stabilization. `transferAuxiliary` first applies
the inverse in Haar coordinates, then `transferGeom`. The inverse identity
proves `transferAuxiliary_pairing` for every lift of the transferred test
to the auxiliary invariant quotient. For raw matches, `Data.graph` supplies
such a lift by multiplying the auxiliary test by `twistDet U.N`.
`transferAuxiliary_matches` gives the resulting formula in the coordinates
of the chosen Haar measures.
