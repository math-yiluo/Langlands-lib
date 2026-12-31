# Separatedness of the residual product

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.15.1,
pp. 85–86, motivates the quotient that remains after dividing out local
lattices. This module derives a sufficient condition for separatedness of
a scheme presentation with a framed Picard factor.

Write $Y$ for the local space, $E$ for the framed group, $D$ for the
residual local group and $M$ for the group of changes of frame. Suppose
$Y,E$ are separated over the base and $D,M$ are affine over it. The
second projection of $Y\times E$ changes under $(d,m)$ by multiplication
by $s(d,m)=\operatorname{mark}(m)/\operatorname{glue}(d)$. When $s$ is
proper, `DiscProduct.ResidualProduct.properShift` packages this formula
as a `ProperShift`, and `separated` proves that the quotient stack is
separated. In `separated_of_kernel` it suffices that $s$ factor by a
finite morphism to the kernel of a group homomorphism $E\to L$ with $L$
separated. The kernel inclusion is a closed immersion, so the composite
is proper. This argument needs neither smoothness of the homomorphism
nor surjectivity of the finite map.

More generally, `ProperShift.separated` applies to an affine group scheme
acting on a separated scheme. For two quotient objects on a test scheme,
`quotientAffineDiagonalStatement` gives a scheme representing their
isomorphisms. The proper shift criterion `ProperShift.proper_diagonal`
makes this scheme proper over the test scheme.

To use this representation in the stack diagonal,
`structural_proper_of_scheme` proves that the algebraic space associated
to a proper scheme over an arbitrary base has proper structural map.
The proof identifies the map with the one induced by the scheme map to
the base. It uses the represented closed diagonal for separatedness,
quasi-compactness on affine tests, identity charts for local finite type,
and preservation of universal closedness by `schemeToSpace`.
