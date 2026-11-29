# Isomorphism classes of simple lisse sheaves on a local field

For a nonarchimedean local field `K`, a specified separable closure `Ω`
in the same universe, and a prime `ℓ`, `SimpleFieldLisseSheaves ℓ K` is the
full subcategory of arithmetic lisse sheaves on `Spec K` whose objects are
simple. The objects of its Mathlib skeleton are genuine isomorphism
classes of these simple sheaves.

`fieldMonodromySimpleClassEquiv` identifies that quotient with the
disjoint union of the positive-rank `IrreducibleLadicClass K Ω ℓ` spaces
in any carrier universe. The rank of the geometric stalk is positive
by irreducibility of the monodromy action. The published field monodromy
comparison gives a class in this rank whose every representative is
intertwined with the geometric stalk. Isomorphic sheaves give
intertwined actions by functoriality. Equal Galois classes give isomorphic
sheaves by full faithfulness of field monodromy. Every irreducible class
has a simple lisse realization by the same field monodromy theorem.
`fieldMonodromySimpleClassEquiv_rank` identifies the image rank with
the dimension of the geometric stalk.
`fieldMonodromySimpleClassEquiv_rep` records the invertible intertwiner to
every representative of the image class.

Laumon (1987), `laumon-1987-fourier-weil`, (2.1.2) and (2.1.2.1),
p. 152, gives the continuous finite-coefficient module convention
and the fiber-functor identification with sheaves. This passage to
genuine classes uses the Library's field monodromy comparison for the
chosen separable closure.
