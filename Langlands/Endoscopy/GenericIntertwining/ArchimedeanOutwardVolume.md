# Entry measures and outward walls

The comparison in AGIKMS, arXiv:2410.13504v3, §1.7 and Theorem
1.8.1 involves a scalar multiplying the unnormalized intertwining
integral. During the reduction in §§2.1–2.3 a change of coordinates
on each rank-one domain changes this scalar. The following calculation
in the smooth model uses just the walls crossed going away from the
base chamber.

Write \(C_j\) for the finite set of positive directions crossed from
the base to the label \(j\). Suppose bases \(B\) at scale \(r\)
give the outward wall factors \(q_\alpha\), and bases \(C\) at
scale \(s\) give unit volume on all rays in the spectrum. Both
scales are nonzero. `OutwardWalls.measure_eq` proves
\[
   \mu_{C,s,j}=\left(\prod_{\alpha\in C_j}q_\alpha\right)\mu_{B,r,j}.
\]
Indeed, the relative volume lemma for a gallery can be restricted to
directions positive at the base. Remeasuring one wall with the second
set of bases gives a new scalar \(d\). The vector volume criterion for
the realized wall gives \(d=1\). Composing the resulting relative
volumes proves the formula, including the empty product.

For an irreducible unitary representation of the zero Levi and a
nonzero form, `OutwardSteps.splitMeasure_entry` uses the unit bases of
the detected normalization for \(C\). For a source entry frame \(B\)
and a target frame \(E\) related by the signed representative, entry
transport identifies the first frame's label measure with the target
entry volume. Thus the split measure equals the target entry volume
times `entryCorrection`, the product of the source vector scales.

`PositionedComparison.entry_measure` obtains the required steps and
nonzero form from a positioned comparison and a detected spectrum.
Nonvanishing of the split measure gives strict positivity of the
correction. `RootSpectrum.entryMultiplier` multiplies the ground
product by this correction. `entry_value_iff` shows that integral data
matching the target volume and this multiplier have regular value
\(A'\) precisely when \(A'\) is the positioned operator.
`entry_value` applies this result to the explicit `entryData`.
The assumptions on irreducibility and unitarity here concern the
restriction to the zero Levi.
