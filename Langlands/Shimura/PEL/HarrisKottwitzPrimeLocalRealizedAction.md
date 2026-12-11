# The integer-order action on a realized frame lattice

`LatticeRealization.transportedAction` conjugates the localized order action
by the realizing isomorphism. The transported action of each integer-order
element preserves the realizing scheme's integral away Tate image because
the corresponding endomorphism of the original tuple preserves the frame
lattice.

On a connected locally Noetherian test the reflection theorem gives an actual
endomorphism for each integer-order element. Injectivity of localization on
actual endomorphisms gives the ring homomorphism `integerOrderAction`.
The theorem `localizedIntegerOrderAction_eq_transportedAction` identifies its
extension to the prime-local order with the full transported action, using
that the integer-order inclusion generates the prime-local order by
localization. This is the order-action step in the lattice normalization of
Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2008),
Proposition 1.4.3.3.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
