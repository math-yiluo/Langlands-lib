# Finiteness of Cartan conjugacy classes

`exists_finset_cartanSubalgebra_conj` proves that a linear real reductive group of inner type has a finite set of Cartan subalgebras representing all conjugacy classes under its zero group. In particular it applies when the real points are connected in the sense used in `CartanSubgroupStatement`.

The proof uses the compact space of orthonormal frames for the positive involution trace form whose entries commute and whose span is stable under the involution. Orthonormality and commutativity are closed conditions. Involution stability is the closed equation that each involuted basis vector equal its orthogonal projection to the span. Thus the frame space is closed in a finite product of compact spheres. Each span is an abelian involution-stable subalgebra of rank dimension, hence a Cartan, and every involution-stable Cartan has such a frame.

`eventually_exists_conjSubalgebra_eq_engel` uses the local conjugation slice at a regular Cartan element. Each nearby Lie regular element lies in a conjugate Cartan, which equals its Engel subalgebra since both have rank dimension. For a nearby frame, the same linear combination of its entries gives a nearby Lie regular element, so the two frame spans are conjugate. Compactness gives a finite subcover by these neighbourhoods. Every Cartan can be conjugated to an involution-stable one, giving the result for all Cartans.

This compactness proof establishes the finiteness clause of the Cartan subalgebra structure theorem in Wallach, *Real Reductive Groups I* (1988), §2.3, printed pp. 56–59. It uses the common Cartan dimension in `CartanDimension`, the rank-dimensional Cartan criterion in `CartanMaximalAbelian`, and the existence of involution-stable conjugates in `CartanThetaConjugacy`.
