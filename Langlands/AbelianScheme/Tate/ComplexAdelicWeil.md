# The finite-adelic comparison of complex Riemann and Weil forms

The exponential roots of unity determine a basis of the actual full Tate
twist in the global sections of `Spec ℂ`. The basis is obtained by transporting
`complexExponentialIntegralBasis` through the global-sections isomorphism.
Its rationalization is `finiteAdeleBasisOf` for the given comparison of
rationalized profinite integers with the finite adeles.

The finite Riemann formula determines each coordinate of the full integral
Weil pairing on periods. The proof compares those coordinates after evaluating
in `ℂ`, where the coordinate of the exponential generator is the chosen
exponential root. The scalar extension follows from bilinearity and the
formula for the actual rational Weil pairing on rationalized integral points.
The resulting pairing is valued in the actual rationalized Tate twist.

The finite formula is the Riemann form description of the polarization Weil
pairing in J. S. Milne, *Abelian Varieties* (1986, author revision 2022), §16,
Example 16.3, which cites D. Mumford, *Abelian Varieties* (1970), §24, p. 237.
The comparison here assumes that formula and performs the passage from the
finite pairings to the finite-adelic pairing.
