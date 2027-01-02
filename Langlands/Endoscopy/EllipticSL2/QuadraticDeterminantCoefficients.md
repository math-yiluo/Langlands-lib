# Which elliptic coefficients are determined by matching?

Fix SL₂ over a number field \(K\), the quadratic presentations \(p\),
the trace index \(T\), an adelic group volume and orbital data \(M\).
Let \(V\) give an adelic volume for each norm-one torus and let \(v(t)\)
denote `traceVolume T V t`, the covolume of the torus at trace \(t\).
The same volume factors occur on the diagonal side in `M.elliptic`.

`Expands M V A B` asks that

\[
 M.\mathrm{elliptic}(f,V)
 = \sum_t A(t)M.\mathrm{stable}(f,t)
 + \sum_{u} B(u)h(u)
\]

for every continuous compactly supported adelic group test \(f\) and
every `FiniteTests` family \(h\) satisfying `M.MatchesTori f h`.
Here \(t\) ranges over nonsplit rational traces, \(u\) over the disjoint
union of regular rational points of the tori, and \(h(u)\) denotes the
diagonal evaluation `restriction h u`. The coefficient functions may be
arbitrary complex functions. The test tables have finite support.

## Exact ambiguity and normalization

`expands_iff` characterizes this property by the two conditions

\[
 A(t)=v(t)/2,\qquad \sum_{T.\mathrm{tr}(u)=t}B(u)=v(t)/2
\]

at every trace. `pairCoeff_tr` identifies the second sum with
\(B(E,z)+B(E,z^{-1})\), since the fibre has just those two distinct
points. Thus changing the point weights by an antisymmetric function
preserves the formula.

For weights depending only on the quadratic extension \(E\),
`expands_tori_iff` forces the weight to be \(\mathrm{covol}(V_E)/4\).
Every such torus contributes a regular point by
`exists_regular_torus_point`. Conversely `traceVolume_tr` identifies both
covolumes over each trace, and `pairCoeff_trace` evaluates the sum of a
constant on this fibre using `TraceIndex.card`.
`expands_normalized_iff` factors out the covolumes on both sides and
gives exactly \(1/2\) at each stable trace and \(1/4\) on each torus.
Cancellation uses `adelicVolume` and `SL2.isConnectedReductive_torus`
for strict positivity. There is no Tamagawa normalization hypothesis.

## Proof

`expands_standard` starts from `SL2.elliptic_eq` with the given group test
also used for the stable term. The existence of the coefficient data follows
from `SL2.labesseLanglands` applied to zero weights. `SL2.elliptic_eq`
identifies their coefficients with \(1/4\). Rewrite the torus sum as a sum
on the disjoint union using `Summable.tsum_sigma`. Multiplication by
arbitrary point weights preserves finite support by `restriction_finite`.

For `weighted_restriction` regroup this sum by the fibres of `T.tr`.
`matchesTori_iff_signed` identifies the common value of \(h\) in a fibre
with the signed table of the group test. This proves sufficiency of the
two displayed conditions by comparison with `expands_standard`.

For necessity, `exists_pair_iff` in `QuadraticDeterminantImage` realizes
arbitrary finitely supported stable and signed tables together.
`exists_matching` in `QuadraticDeterminantInterpolation` supplies a
matching torus family for that same test. Compare the asserted expansion
with the standard one, set one table to zero and the other to a singleton
indicator, and then exchange them. These tests determine the stable weight
and the sum of the two torus weights separately. The argument applies to
the regular elliptic expansion above with continuous compact group tests.
