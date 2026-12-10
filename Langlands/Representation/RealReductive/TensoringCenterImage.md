# Finite-dimensional center images in tensoring

A central operator on a finitely generated module is determined by its values on finitely many generators. The evaluation map on those generators embeds the image algebra `centerAction` in the product of their central orbit spaces. When each orbit space is finite-dimensional, the center therefore acts through a finite-dimensional algebra.

The compatibility of the compact and Lie algebra actions extends to the enveloping algebra by tensor algebra induction and the enveloping quotient. For an irreducible Harish-Chandra module this makes the enveloping span of the compact orbit of a nonzero vector stable under the compact group. The span is also stable under the Lie action, so irreducibility makes it the whole module. The compact orbit space is finite-dimensional, and any basis gives finitely many enveloping generators. The same finite generation holds after tensoring with a finite-dimensional Lie representation by `moduleFinite_tensorLie`.

These facts implement the finiteness argument used by Knapp in *Representation Theory of Semisimple Groups* (1986), §X.9, Proposition 10.41, for the central decomposition that precedes the tensoring functor.
