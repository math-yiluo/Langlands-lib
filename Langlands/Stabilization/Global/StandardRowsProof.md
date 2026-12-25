# Expanding a local row

`standardRows` proves `StandardRowsStatement`. It implements the
expansion of Arthur, *The endoscopic classification of representations*,
§3.5, pp. 154–158, (3.5.6) and the elliptic regrouping of (3.5.7).

Apply `StandardFourierStatement` with the assumed R-group trace formula
to every inducing block. The positivity at the identity and the choice
of the first lift supply `Leading`. The two row descriptions then use
the same labels.

For an arbitrary tuple of individual tests, first apply the inverse
Langlands transition. Expand the sum over occurrences on the other
side as a sum over its finite standard support and a dependent sum over
lifts and placements. On each standard index apply Fourier inversion.
For each lift apply `constantTerm` and distribute the two coefficients
through the sum over placements. Associativity of multiplication
identifies the resulting entries one by one.

For finite classes use the class map of the elliptic orbits. Membership
in the row implies that the standard index belongs to the support of
the inverse transition. Its class is therefore the leading class.
Transporting that equality through descent at both occurrences proves
the required class identity. Finiteness of the fibres is part of the
descent hypothesis.
