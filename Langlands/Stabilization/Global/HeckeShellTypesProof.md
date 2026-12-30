# Uniform finiteness of spectral pairs at a Hecke bound

`Langlands.Stabilization.Global.heckeShellTypes` proves `HeckeShellTypesStatement`
using the finite-label condition `AdelicSpectrum.IsSemiFinite.finite_labels`.
Fix the chart, semi-finite coefficients, a finite set \(V\) containing the
ramified places, a Hecke bound \(b\) and a real bound \(R\).

Choose the compact type \(U\) from `HeckeShellTypes.infinite_type` and the
compact open subgroup \(J\) at the finite places in \(V\) from
`HeckeShellTypes.finite_level`. Both choices work for every test satisfying
\(b\). Apply `finite_labels` to \(U,J\) with the positive radius
\(\max(1,R)\). The resulting finite set of pairs \((\nu,c)\) is the
desired set, with \(c\) the spherical character outside \(V\).

Indeed, suppose the trace of the part at \((\nu,c)\) is nonzero on such a
test \(f\) and the imaginary size of \(\nu\) is at most \(R\).
By `HeckeShellTypes.nonzero_part` some constituent has nonzero coefficient
in that part and nonzero character value on \(f\). The latter gives
`HasInfiniteType` for \(U\). Since \(f\) is bi-invariant under \(J\), the
same test witnesses `TraceAtLevel` for that constituent. These facts and
\(R\leq\max(1,R)\) give membership in the chosen finite set.
