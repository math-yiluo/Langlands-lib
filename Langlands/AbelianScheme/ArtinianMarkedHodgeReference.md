# Changing the reference of a marked Hodge step

Over a commutative local Artinian \(\mathbb Q\)-algebra with a square-zero ideal, take abelian schemes with finite affine covers and rational isomorphisms of their reductions. A marked Hodge step is the inverse image of the lift's Hodge step under the contravariant corrected pullback of the marking. Composition of markings acts by successive inverse images.

For a compatible tower \(k\to R\to T\) of commutative rings, take a reference over \(k\) and a lift over \(R\). Suppose the map sends the ideal \(I\) of \(R\) into the ideal \(J\) of \(T\). The induced map \(R/I\to T/J\) extends the marking. `scalarCompReductionIso` takes the comparison from successive to direct scalar extension, reduces it modulo \(J\), and passes it to the rational category. `scalarDirectMark` composes the extended marking with this comparison.

For local Artinian \(\mathbb Q\)-algebras \(R,T\) with compatible rational structures, square-zero ideals \(I,J\), and finite affine covers of the reference and the lift, ordinary degree-one de Rham pullback carries the new marked step from the direct reference to the successive reference. Its image is the \(T\)-span of the scalar images of the original step. The proof uses functoriality of corrected pullback and the scalar span identity. The comparison comes from an actual isomorphism, so its corrected pullback agrees with ordinary pullback.

Lan, *Arithmetic compactifications of PEL-type Shimura varieties*,
14 March 2021 revision, Proposition 2.1.6.4 and Corollary 2.2.4.8,
printed pp. 133–135 and 157 (PDF pp. 161–163 and 185), supply the corrected
comparison and the filtered lifting criterion. The inverse-image and span
identities follow from their pullback maps on degree-one de Rham cohomology.
