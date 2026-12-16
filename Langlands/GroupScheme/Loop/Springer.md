# The section condition on the affine Grassmannian

`SpringerDatum` gives a scheme \(V\) over the disc with a left
\(G\)-action, a reference section \(\gamma\), and an open of \(V\).
For Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§3.2–3.3,
pp. 40–42, one uses the adjoint action, the Kostant section at the
chosen characteristic, and the regular open. The construction also
allows a characteristic fibre as the target.

`D.Sections x` consists of equivariant morphisms from the disc torsor
of `x` into the pullback of \(V\), taking its frame to \(\gamma\)
after restriction to the puncture. This uses the left torsor convention
for associated sections. `D.locus U` selects the framed classes
admitting such a section whose image on the torsor lies in \(U\).
Pullback of sections respects both conditions, so this defines a
subfunctor on arbitrary test algebras. Transport along a framed
isomorphism shows that any representative can be used to test
membership.

`D.fibre` uses the whole target, and `D.regularPart` uses the designated
open. `D.regularInclusion` is the resulting inclusion of functors.
These are loci defined by existence of sections. Their definitions do
not require a separation assumption on the target, nor do they assert
that the inclusions are represented by immersions.
