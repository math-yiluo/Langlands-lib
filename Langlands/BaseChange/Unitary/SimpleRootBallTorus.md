# Extending the split torus over the integers

To use the hyperspecial subgroup in the root filtration of W. Casselman, *The unramified principal series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), §1, pp. 390–391, we need an integral action of the given split torus. This module derives the extension from the integral torus in the rational Borel model.

After maximal unramified base change, choose split coordinates on the generic torus compatible with its integral model. A point in the common kernel of the character valuations pulls back under this isomorphism to a tuple whose projections all have valuation one in multiplicative notation. Each projection thus comes from a unit, so the tuple maps to an integral point. This proves `torus_kernel_integral`.

The split subtorus maps its valuation kernel into that of the ambient torus. The split torus closure theorem now applies using the intersection of the unramified integers with the ground field. Composing the resulting closed immersion with the integral torus inclusion gives `exists_split_extension`. Its generic map agrees with the prescribed split inclusion via the displayed generic isomorphism.
