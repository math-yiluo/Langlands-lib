# Reciprocal Haar moduli for covered block radicals

The normalized pairing of Jacquet modules for opposite parabolics uses the
identity that the two radical moduli multiply to one on the common Levi.
The moduli here are the Haar scaling characters of the actual conjugation
actions. They give the half-modulus twists in Kaplan–Lapid–Zou, §5.1.

`ClosedSemidirect.Triple.centralLift_modulus` concerns a continuous
homomorphism \(q : E \to G\) of locally compact groups, with \(E\) Hausdorff,
whose kernel is central and killed by an exponent \(e\), together with a
continuous homomorphic section \(s\) of the radical \(U\) of a closed semidirect triple of \(G\)
on which the \(e\)-th power map is surjective. It transports conjugation
through the splitting: the modulus of the lifted radical at an element of the
preimage of the Levi equals the modulus of \(U\) at its projection.

`blockModulus_mul_opposite` holds over an infinite Hausdorff topological
field whose general linear group is locally compact. It first compares the
linear radicals at a diagonal Levi element. Inverse transpose carries conjugation by that element on the
upper radical to conjugation by its inverse on the lower radical. The
product of the two moduli is a character of the product Levi, and unit
diagonals determine it by the diagonal and transvection generation argument
over infinite fields. `kpParabolicModulus_mul_opposite` gives the product identity for the two covered radicals by applying `kpOppositeModulus_inverse` on their common Levi. There the field is a
nonarchimedean local field of either characteristic, and the coefficient group
is the group of \(n\)-th roots of unity in the field with \(n\) nonzero in it.

## Source

Kaplan, Lapid, and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local
field*, §5.1, printed p. 1067. DOI `10.1090/ert/659`.
