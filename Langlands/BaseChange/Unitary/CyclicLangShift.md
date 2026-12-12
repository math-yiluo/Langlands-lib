# Lang maps for cyclic products

The automorphism `cyclicLangShift φ` of a finite nonempty product of identical groups shifts the coordinates forward and applies `φ` at the wrap. Its power through one complete cycle applies `φ` on every coordinate. To see this, evaluate iterates at the first coordinate, then commute a complete circuit with the shorter iterate that reads a given coordinate.

For the Lang equation, the non-wrap coordinates determine each successive unknown by right multiplication by the corresponding target coordinate. The wrap is then the Lang equation for `φ` with target the ordered product of all targets. A power through several complete cycles gives independent Lang equations for the corresponding power of `φ`.

This extends the exchange and product calculations in `LangProduct` to a cycle of arbitrary length. The cyclic coordinates in `SimilitudeEtaleCycle` give the shift and wrap used for unramified coefficient algebras.
