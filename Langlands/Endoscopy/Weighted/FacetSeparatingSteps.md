# Subdivision with separating directions

`SeparatingSteps.constant` reduces constancy of a function on positions to
its constancy on short steps in invariant integral directions whose different
weights remain different in the residue field. A short step is one with
`NoCrossing` on a prescribed positive grid. The displacement on roots must
be a positive rational multiple of the direction. The theorem assumes
`SeparatingDirectionStatement` and the same realized normalized chart,
prime and rank hypotheses as that statement.

For a single line, `line` retains the step size in the construction of
`NoCrossing.subdivide` from `FacetFixerSteps`. For a pair of coordinates,
the difference of their shifts is affine in the line parameter, say
\(A+tB\). If \(B\ne0\), the crossing of a grid level \(j/e\) occurs at
\(j/(eB)-A/B\). A common denominator for all the numbers \(1/(eB)\) and
\(A/B\) gives a subdivision of the unit interval without interior crossings
in each step. The proof of `grid_step` derives a positive slope from a
strict reversal, so the zero slope causes no exception. The transport
equations are affine and hold throughout. `on_line` applies constancy on
each short step along this subdivision.

For two arbitrary positions, induct on the number of roots where they
differ. If none differ, the zero direction works, even if the positions
differ centrally. Otherwise `SeparatingDirectionStatement` supplies a
direction vanishing on all roots of agreement and nonzero on some other
root. Move far enough in that direction to match the destination on this
root. Negate the direction for a negative step, using `SeparatesWeights.neg`.
The new position satisfies the transport equations by invariance of the
direction. It agrees with the destination on a strictly larger set of
roots, so induction finishes the comparison.
