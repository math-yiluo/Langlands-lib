# Orientation of the right-frame spectrum

The right-frame polynomial uses inverse position values. At an unramified place in an actual cuspidal presentation with an invariant positive form, the ordinary spherical spectrum has its complex conjugate equal to its inverse. Each local component inherits the form from its embedding into the finite automorphic representation. The standard spherical Hecke equations then give the conjugate-inverse identity.

If a polynomial has roots \(q a t^{-1}\) over the embedding \(j\), with \(q\) real and \(t\) ranging through such a spectrum, it has roots \(q\overline{a}t\) over `clozelFrameEmbedding j`. This embedding composes \(j\) with complex conjugation. The proof uses preservation of root multiplicity under the conjugation of the polynomial and the multiset identity for the spectrum. For an algebraic Hecke character, conjugating the values gives another algebraic Hecke character by swapping the two integral exponents at each complex place.

This is a derived change of scalar embedding for comparing the inverse position values in `KottwitzFramePolynomial` with the ordinary spectrum. Clozel's local calculation appears in *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, §5.2, (5.24)–(5.31), printed pp. 140–141.

`clozelFrameEmbedding` uses `NumberField.ComplexEmbedding.conjugate`.
