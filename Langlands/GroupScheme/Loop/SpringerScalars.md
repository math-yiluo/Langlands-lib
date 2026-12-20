# The affine Springer condition under extension of coefficients

For the change of coefficients in Ngô §3.5.1, take a scheme action of a
group scheme $G$ on $V$ over $S$. Let $k\to K$ be a map of commutative
rings. Suppose the $K$-disc in $S$ and its section of $V$ are obtained
from the $k$-disc and its section by changing coefficients. Then
`DiscScalars.springerIso` identifies the affine Springer functor of the
second coefficient ring with the original functor evaluated on the
underlying $k$-algebras. Here the fibre uses all sections satisfying the
framing condition. The chosen open in $V$ is part of the specialization
data and imposes no further condition on this fibre.

On a test disc there are two iterated pullbacks of $G$ and of $V$.
Comparing each with the direct pullback gives compatible isomorphisms of
groups and targets. `sections` transports equivariant maps on the torsor
by these isomorphisms. The composite with the projection to $V$ is
unchanged by `sections_fst`.

The pullback adjunction expresses the prescribed value as equality of
maps from the punctured test disc into $V$. The frame is unchanged and
the two prescribed maps agree by the coefficient hypothesis. This gives
`sectionEquiv` on framed representatives. Existence of a section thus
corresponds on both sides, so the natural isomorphism of Grassmannians
restricts to the claimed natural isomorphism on the fibres.
