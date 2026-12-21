# Integrating a windowed class in stages

`CommonCentralizerMeasures.orbitalTerm` multiplies an orbital integral by
the mass of the quotient of the centralizer $Z$ by its rational subgroup.
Both measures come from the same `CommonCentralizerMeasures`.

`CommonCentralizerMeasures.projectedClassPeriod_eq` assumes that this mass is
finite and that the conjugation test with its compact window factors through
$Z\backslash G$ as $w$. It gives integrability of $w$ for the orbital measure
and identifies the projected class period with its orbital term.

The proof first uses `projectedClassPeriod_unfold` to integrate over
$(\Gamma\cap Z)\backslash G$. On $G$ the windowed function is measurable
by continuity of lifted conjugation and compactness of the window. The
factorization gives left $Z$-invariance. The two quotient-in-stages theorems
`IsCompatible.integrable_descend_iff_of_le` and
`IsCompatible.integral_descend_eq_smul_of_le` then give the results. This is
the finite-volume step of the geometric unfolding, applied after truncation.
`CommonCentralizerMeasures.rationalClassPeriod_eq` takes the projection to be
the identity to obtain the ordinary version with the same normalizations.
