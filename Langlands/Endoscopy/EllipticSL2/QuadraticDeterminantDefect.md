# The elliptic expansion as a test for a mixed row

Take SL₂ over a number field with quadratic presentations \(p\), trace
index \(T\), adelic group volume and orbital data \(M\). Let \(V\) be a
family of adelic volumes on the norm-one tori. Write \(v(t)\) for
`traceVolume T V t`. For a group function \(f\) and a proposed family
\(h\) of torus functions, `defect` is the difference

\[
 M.\mathrm{elliptic}(f,V)
 -\left(\sum_t\frac{v(t)}2 M.\mathrm{stable}(f,t)
        +\sum_u\frac{v(T.\mathrm{tr}(u))}4 h(u)\right),
\]

where \(h(u)\) denotes `restriction h u` on the regular rational points.

## One exceptional point

If \(f\) is continuous and compactly supported and `FiniteTests h` holds,
`defect_eq` writes the difference as

\[
 \sum_u\frac{v(T.\mathrm{tr}(u))}4
     \left(\operatorname{signed}(M,f,T.\mathrm{tr}(u))-h(u)\right).
\]

Use `exists_matching` to obtain a matching family for \(f\), substitute
it into `expands_standard`, and cancel the stable term. Both torus sums
have finite support by `restriction_finite`, so they can be subtracted
term by term. Apply `matchesTori_iff_signed` to the matching family.
If the proposed family matches at every point other than \(u=(E,z)\),
`defect_single` leaves only the term at \(u\), with \(v(T.\mathrm{tr}(u))\)
equal to the covolume of \(V_E\).

Use the mixed data of `QuadraticDeterminantIsolation`, with distinct real
places, a finite set of finite places, nonsquare local radicands, finite
choices and quotients, real units and the given real measures. For an
isolated probe \(D\) at a row \(v\), let \(L(v)\) and \(Q(v)\) denote
the linear combinations of `Mixed.groupRows` and `Mixed.rows` with its
source and target coefficients. With the leading factor \(m(v)\) from
`multiplier`, `Probe.Isolated.scaled_defect` gives

\[
 m(v)\operatorname{defect}(M,V,D.f,D.h)
     =\frac{\mathrm{covol}(V_E)}4\bigl(L(v)-Q(v)\bigr).
\]

This uses `total_linearCombination` and the torus evaluation in `Probe`.
The complementary coefficient has signed sum one by `Selection.outside_unit`.
Since \(m(v)\) is a unit and the torus covolume is positive by
`adelicVolume` and `SL2.isConnectedReductive_torus`, vanishing is
equivalent to `D.Matches`. Inversion invariance of `D.h` gives the same
criterion. Indeed, `TraceIndex.fibre` supplies the distinct inverse point
where matching holds by isolation. The two signed totals agree by
`total_true`. Conversely, matching at the exceptional point completes
`MatchesTori`, so all values are invariant. The single exception matters,
since a general sum of discrepancies can have cancellations.

## Families and fixed translates

With a `Grid` and isolated probes in its cells, `Grid.invariant_iff_agreement`
applies `Grid.agreement_iff` to the inversion criterion. If the set of
selected real places is nonempty, the real group has its Borel measurable
space, the real group measures are Haar and the finite domain \(W\) is
open, `Grid.defect_iff_values` applies `Grid.values_iff`. Vanishing of the
scalar differences on the grid is then equivalent to agreement of all
transferred and proposed values, including singular coordinates.

`Grid.matchesTranslates_of_defect` takes the family indexed by the positive
twisted centre. It allows a different volume family for each scalar
comparison. In addition it assumes `Mixed.ConormsOn` for **every** finite
subset of the centre of size at most \(k+1\), where \(k\) counts sampled
family indices. This requires the given twisted group and endoscopic tests
\(f,g\) to have the two orbital expansions at every linked conorm and
orbital datum, with common calibrated coefficients on that subset. The
calibration uses the specified singular real tuples with zero imaginary
parts, their measures and the index map \(\pi\). Coefficients may vary
between subsets, while \(f,g\) and the family of source and target
combinations stay fixed. `Mixed.FamilySamples.conorms_iff_finite` extends
these decompositions to all translates. Combine `Grid.agreement_iff`
and `Mixed.Conorms.matchesTranslates` to obtain matching of \(f,g\) at
all corresponding translates. The scalar tests are auxiliary and supply
no conorm decompositions on their own.
