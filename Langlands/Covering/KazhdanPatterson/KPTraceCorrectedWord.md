# Hecke words in a changed local coordinate

The spherical transfer calculation for the trace comparison in Flicker and
Kazhdan (1986), §§19–20, uses both Hecke operators and their adjoints. A
change of the lifted level affects how every letter acts on the cover test.
This module derives the corresponding local matching rule from
`tameWordMatch` and the transport identities in `KPTracePowerCoordinate`.

Let $J$ identify the twisted extension with the local factor and let $e$ be
an automorphism of the extension. Write $a=JeJ^{-1}$. The coordinate
`correctedCoordinate` is $a\circ J$, which takes $x$ to $J(e(x))$.
If $e$ preserves power coordinates, `matching_of_corrected` recovers
matching for $u$ from matching for $u\circ a$. Indeed the twisted star of
$y$ projects to $y^n$, so `PreservesPowerCoordinates.matching` applies at
every regular argument used by `kpTraceFiniteMatch`.

Assume `KPSphericalOrbitalTransferStatement`, rank at least two and the
specified tame level, measure and uniformizer. If $f$ and $u\circ a$ form a
`SphericalPair`, `correctedWordMatch` proves matching in the original local
factor after insertion of any finite word, using the changed coordinate
on the cover. Pulling the inserted test back along $a$ moves the change
past the whole word by `kpTraceInsertWord.comp_hom`. This reduces the
claim to `tameWordMatch` for the given spherical pair. The integration
variables and their Haar measure stay fixed.
