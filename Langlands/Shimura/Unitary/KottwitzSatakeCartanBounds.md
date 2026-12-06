# Cartan triangularity in geometric cocharacter coordinates

`cocharacterDominanceLE a b` requires equal multipliers and equal total
exponents on every CM-section label. At each label every suffix sum for
`b` is at most the corresponding suffix sum for `a`. Equality of all
suffix sums recovers the individual exponents. The dominant, fixed
cocharacters below a given cocharacter form a finite set. The last
coordinate at each label supplies a lower bound for all the coordinates
of a dominant element, and the prescribed total then bounds them above.

`IwasawaExponents.cocharacterDominanceLE_of_level_mul` computes the
Iwasawa exponent of a left translate of a dominant cocharacter point by
an integral level element, up to this dominance bound, for positive
matrix size \(n\). At each geometric
label the Iwasawa decomposition gives an upper triangular representative.
The determinants of the two integral factors have valuation one because
both factors and their inverses are integral. The resulting equality of
total exponents holds at every label. At conjugate labels the two totals
add to \(n\) times the multiplier exponent, and \(0<n\) permits
cancellation of \(n\). Applying the minor estimates from
`Langlands.Group.GL.CartanProof` to each trailing principal minor bounds
the suffix sums. The argument uses the norm valuation of the geometric
field, so the same estimates apply over both base and extension levels.

These are the dominance bounds for the triangular spanning argument in
Cartier, *Representations of \(p\)-adic groups: a survey*, Corvallis Part I
(1979), §4.2.
