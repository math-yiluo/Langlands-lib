# A Harris reference lattice with the prescribed completion at \(p\)

For a prime-local Harris–Kottwitz datum, `referenceLattice` is a full
integer lattice in the regular rational module. It is stable under
left multiplication by `integerOrder`, and its \(\mathbb Z_p\)-span
under \(a\mapsto 1\otimes a\) is the datum's lattice. The rational
Harris trace form takes integer values on `referenceLattice`.
`referenceLatticePairing` is its alternating, nondegenerate integer
restriction.

The proof applies `exists_integralLattice_of_padicSpan` to the integer
order. Stability follows on both sides of the resulting intersection
because the integer order is an algebra and the prime-local order
preserves the given p-adic lattice. Self-duality makes the rational
pairing values of the intersection p-adically integral. In an
integer basis of that intersection, each Gram entry has denominator
a p-adic unit by `PadicInt.isUnit_den`. The product of these
denominators clears the form on the entire lattice by bilinearity.
Scaling the intersection by this product preserves the left action
and its p-adic span. `integerPairing` then gives the integer form.

This is the reference lattice construction used in choosing a
principal tame level for the integral PEL moduli problem, as in Lan,
*Arithmetic compactifications of PEL-type Shimura varieties* (2008),
§ 1.4.3.
