# Counting the exponents of a special class

Let a section in orthogonal degree $2(m+1)$ match the discrete real sum.
Fix a chamber $C$ and a signed permutation $u$ whose exponent belongs to
`OrientedSpectrum` for this section. Such a permutation exists by
`OrientedSpectrum.exists_exponent` and `Chamber.signedSpectrum_iff`.
`ParityMoves u` consists of all signed permutations with the same sign
product as $u$. The map in `OrientedSpectrum.moveEquiv` sends a move in
this set to its signed exponent and gives a bijection onto the oriented
spectrum.

The key point is the possible zero weight. By `OrientedSpectrum.iff_parity`
all moves in the prescribed parity give oriented exponents. Another parity
can occur only under outer stability, so `MatchesOrthogonal.stable_iff_zero`
gives a zero in the ordered list. The involution `toggle` reverses the
sign at this source coordinate before applying the permutation.
Factoring that term from the sign product shows that the parity changes,
while `Chamber.exponent_toggle` proves that the exponent stays fixed.
This gives surjectivity in `OrientedSpectrum.iff_move`. Equal exponents
give equal torus monomials, so injectivity follows from
`Chamber.orbit_injective` within one parity.

Toggling any one coordinate interchanges the two parity sets. There is
at least one coordinate, obtained from `chamberOrder` at `none`. Thus
`card_parityMoves` counts half of the $(m+1)!\,2^{m+1}$ signed permutations.
`OrientedSpectrum.card` gives $(m+1)!\,2^m$ distinct exponents for the
chosen special class. This count precedes any quotient by the real Weyl
group and does not determine the number of representations in a packet.
