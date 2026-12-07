# Adjacent exchanges of square-integrable blocks above −1

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.1 (2), show
that the normalized operator N(w, π, s) is holomorphic when the blocks
are tempered and Re(s_a − s_b) ≥ 0 for every inversion (a, b) of w. This
module extends the case of one adjacent transposition of
square-integrable blocks: the real part of the exchanged difference may
be any number above −1.

`adjacentSwap_normalizedHolomorphic_of_neg_one_lt` assumes the
following.

- The normalized cocycle relation `NormalizedCocycleStatement`.
- Holomorphy and nonvanishing of normalized operators for tempered blocks
  on the closed positive chamber, `TemperedHolomorphyStatement`.
- Blocks that are irreducible, admissible, unitarizable and
  square-integrable modulo the center.
- Indices i and j = i + 1 and a parameter s with −1 < Re(s_i − s_j).

Under these assumptions the normalized operator for the transposition
(i j) is holomorphic at s.

## Proof

If Re(s_i − s_j) ≥ 0, the tempered statement applies directly, since
square-integrable blocks are tempered.

Otherwise −1 < Re(s_i − s_j) < 0. The operator depends only on the
difference of the two exchanged parameters, so the proof works on the
slice with parameter z at i and 0 elsewhere, at the point z₀ = s_i − s_j.
At this point all real parts of parameter differences lie strictly
between −1 and 1. The irreducibility of products of square-integrable
blocks in a strip of width one shows that the induced representation of
the exchanged blocks at the exchanged slice point is irreducible.

Take a normalized slice presentation whose denominator vanishes at z₀,
and extend it to a full normalized presentation R. Apply the tempered
statement to the exchanged blocks, where the real part of the exchanged
difference is −Re z₀ > 0. It gives a presentation Q whose value at the
exchanged point is nonzero. The cocycle relation for (i j) composed with
itself and a presentation of the identity give an equality of cleared
numerators. Since the denominator of R vanishes, the numerator of Q
composed with the numerator of R vanishes at the slice point. The value
of Q is a nonzero intertwining map out of an irreducible representation,
so it is injective. Hence the numerator of R vanishes at the slice point,
and so does the slice numerator.

Thus every normalized slice presentation has vanishing numerator where
its denominator vanishes at z₀. The point cancellation of the adjacent
slice then gives a normalized slice presentation regular at z₀. Its
extension to all parameters is a normalized presentation whose
denominator at s equals the slice denominator at z₀, so it is regular
at s.
