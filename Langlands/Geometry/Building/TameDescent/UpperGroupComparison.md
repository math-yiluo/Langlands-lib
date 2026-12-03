# Rational points in the common upper group for unramified descent

Kaletha and Prasad use a common maximal unramified field for the two groups in
Bruhat–Tits Theory: A New Approach, §9.2.1 and Theorem 12.9.2. The group
comparison here is the functorial pullback comparison along that field
identification. The lemmas use arbitrary field towers with the same shape.

`upperGroupIso` composes the pullback comparisons along `l → L → K` and
`F → l → K`. The induced map `upperGroupPointMap` is bijective when `L → K`
is bijective. Its compatibility with extension and conjugation follows by
projecting rational sections to the original group. On these projections,
extension and conjugation precompose with the corresponding spectrum maps,
and the required equalities follow from composition of field maps.
