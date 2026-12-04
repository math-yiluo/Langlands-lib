# Intrinsic Levi expansions at generic imaginary parameters

## Statement

`RelativeEisensteinGenericLeviExpansionStatement` concerns nested standard parabolics
\(P = P_I \subset Q = P_J\) over a number field, a compact \(K\) that is Iwasawa for \(P\) and
for the minimal standard parabolic, maximal in \(G(\mathbb A)\), and has maximal inverse
images in the Levi of every standard parabolic, and a closed matrix embedding of group
schemes \(\rho : G \to \mathrm{GL}_N\) with \(N > 0\) (`IsClosedSubgroup rho`). For a square-integrable inducing form \(\psi\) for \(P\) it
provides finitely many square-integrable inducing forms \(v_i\) on \(M_Q(\mathbb A)\) for the
intrinsic parabolic \(P \cap M_Q\), ordinary continuations \(E_i\) meromorphic in coordinates
on domains \(D_i\) whose imaginary traces are open and dense, and which equal the Eisenstein
series of \(v_i\) on a regular chamber, coefficients \(C(k, i)\) continuous in \(k \in K\),
and a function \(S(\lambda, g)\) with the following properties. On
\(D_0 = \bigcap_i \pi^{-1}(D_i)\), where \(\pi\) restricts parameters to the intrinsic
parabolic, \(S\) is meromorphic in coordinates, \(D_0\) has open dense imaginary trace, and
\[
S(\lambda, u\,m\,k) = \delta_Q^{1/2}(m) \sum_i C(k,i)\, E_i(\pi\lambda, m)
\qquad (u \in U_Q(\mathbb A),\ m \in M_Q(\mathbb A),\ k \in K).
\]
On a sufficiently regular intrinsic chamber, \(S(\lambda, \cdot)\) is the relative
Eisenstein series of \(\psi_\lambda\), and that series is absolutely summable.

## Proof

`normalizedLeviSliceBasis` writes the normalized Levi slices of \(\psi\) at all \(k \in K\)
in a finite basis of slices at points \(k_0(i)\), with continuous coefficients, and
`intrinsicNormalizedLeviSliceL2` shows the basis slices are square-integrable for the
intrinsic parabolic. `eisensteinGenericImaginaryContinuation` gives the continuations
\(E_i\) and their domains, and `exists_summable_eisensteinTerm` gives absolute convergence
on a regular chamber.

The restriction \(\pi\) is surjective, and on real parameters it is a linear equivalence.
So the meromorphic pullbacks of the \(E_i\) are meromorphic on \(D_0\), and in any real
coordinates the imaginary trace of \(D_0\) is a finite intersection of open dense sets.

On a regular chamber, `IsIwasawaCompact.eisensteinSeries_sum_mul` expresses the Eisenstein
series of the slice at \(k\) as \(\sum_i C(k,i)\) times the series of the \(v_i\), and the
regular agreement of the \(E_i\) replaces these by continued values.
`relativeEisensteinLeviComparison` identifies the relative series on \(m k\) with the
half modulus times that ordinary series. Left invariance of \(\psi_\lambda\) under
\(U_P(\mathbb A)\) (`IsIwasawaCompact.isLeftInvariantUnder_parameterTwist`, applied to the
radical \(U_Q \subset U_P\)) extends the formula to \(u m k\). Choosing such a decomposition
of each \(g\) defines \(S\). The meromorphic identity theorem, applied in the regular chamber
which is open and nonempty in coordinates, shows that the slice formula holds on \(D_0\) for
every decomposition.

## Source

The slice expansion makes the action of the centre of the Levi \(M_Q\) available for the
application of Lapid's Proposition 5 on \(M_Q\) in §7 of *On Arthur's asymptotic inner product
formula of truncated Eisenstein series* (Clay Math. Proc. 13, 2011), printed pp. 323–324. It
is a derived construction.
