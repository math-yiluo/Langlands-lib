# The coefficient square under a central covering

`CoverTensorLaws` formulates the tensor calculation in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.3.2(2) and
its variant, p. 348. It uses the linear extension of II.3.2(5), p. 282,
in the fixed Haar coordinates of the two fibres. In the application the
filters are those of the unipotent fibres, `L` and `M` are normalized
orbital bases, and `s` and `t` restrict tests by the two constant terms.

The star side is indexed by `I`, the original side by `K`. The map `ξ`
is a split torus isogeny in effective coordinates, with a continuous inverse
up to a positive power. Its integral pullback `b` on roots comes from an
injective real map and takes the whole original root set onto the star
root set. The map `q` on real relative spaces is assumed to preserve the
volume of one basis of the star space and to respect character evaluation.
The coefficient vectors `ρ` and `τ` satisfy the comparison (1) on each
pair of corresponding orbital generators.

The map `P` from the star fibre to the original fibre carries the kernel
of induction into that of induction, so it induces `Q` on the quotients.
Each orbital generator upstairs either maps to zero or to a scalar multiple
of the corresponding generator downstairs. These assumptions express the
input from the covering on distributions. The assertion is conditional on
these properties and the specified vector comparison.

For every lattice `J` the germ isomorphism `e` acts by pullback along `ξ`.
The equality of maps is
\[
(e^{-1}\otimes Q)\rho^{G_\star}_{bJ}=\rho^G_J P.
\]
The coefficients use `basisWeight`, the Gram volume times the product of
signs. The second square uses `rationalRhoJ` for each positive common
denominator, with the lattice and root sets in numerator coordinates
as in the scaled construction of II.3.3–4. The same comparison hypotheses
are required for the scaled data.
