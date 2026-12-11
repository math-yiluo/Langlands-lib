# Reference lattices for a prime-local Harris datum

For a prime-local Harris–Kottwitz datum `Dat`, the class
`ReferenceLattice` packages a full integer lattice in the regular
rational module (`lattice`, `isLattice`) that is stable under left
multiplication by `integerOrder` (`integerOrder_le`) and on which the
rational Harris trace form takes integer values (`isInteger`). The
prime-local frame, realization, polarization, level and comparison
modules are stated for an arbitrary instance of this class, and they
use only these three properties.

Under an instance, `referenceLattice` is the supplied lattice, and
`referenceLattice_isLattice`,
`integerOrder_le_referenceLatticeStabilizer` and
`referenceLattice_isInteger` restate the three fields.
`referenceLatticePairing` is the integer restriction of the trace form
(`referenceLatticePairing_cast`); it is alternating and nondegenerate
(`referenceLatticePairing_isAlt`,
`referenceLatticePairing_nondegenerate`).

The low-priority instance `defaultReferenceLattice` is used whenever no
other instance is supplied. Its lattice also has the datum's lattice as
its \(\mathbb Z_p\)-span under \(a\mapsto 1\otimes a\)
(`referenceLattice_padicSpan`, stated for this default instance). A
different instance, for example a global lattice given with the datum,
can be supplied with `letI` or a local instance.

## The default instance

The default lattice comes from `exists_integralLattice_of_padicSpan`,
applied to the integer order. Stability follows on both sides of the
resulting intersection because the integer order is an algebra and the
prime-local order preserves the given \(p\)-adic lattice. Self-duality
makes the rational pairing values of the intersection \(p\)-adically
integral. In an integer basis of that intersection, each Gram entry has
denominator a \(p\)-adic unit by `PadicInt.isUnit_den`. The product of
these denominators clears the form on the entire lattice by
bilinearity. Scaling the intersection by this product preserves the
left action and its \(p\)-adic span. `integerPairing` then gives the
integer form.

This is the reference lattice construction used in choosing a principal
tame level for the integral PEL moduli problem, as in Lan, *Arithmetic
compactifications of PEL-type Shimura varieties* (2008), § 1.4.3.
