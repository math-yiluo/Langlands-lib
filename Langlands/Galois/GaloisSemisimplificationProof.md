# Semisimplification of continuous Galois representations

`Langlands.GaloisRepresentation.galoisSemisimplification` proves
`Langlands.GaloisRepresentation.GaloisSemisimplificationStatement` (module
`Langlands.Galois.HarrisEvenGeometricMultiplicityStatement`) at its three independent universe
parameters `uK`, `uL` and `uV`, of the field, of the coefficient field and of the carrier.

The statement: let `K` be a field, `L` a field with a topology making it a topological ring, and
`A : Objects K L` a continuous finite-dimensional representation of the absolute Galois group of
`K` over `L`. Then there is `B : Objects K L` that

- is semisimple;
- has the dimension of `A`;
- has the characteristic polynomial of `A` at every element;
- acts trivially at every element that acts trivially on `A`.

In the statement module, `Harris1998MultiplicityOfEvenGeometricStatement`, proved there by
`harris1998Multiplicity_of_evenGeometric`, has this statement as a premise, with coefficient
universe `0`.

## Proof

The proof applies the general `Langlands.FiniteRepresentation.exists_semisimplification` (module
`Langlands.Weil.Representation.Semisimplification`) to the underlying representation
`A.val : FiniteRepresentation L (Field.absoluteGaloisGroup K)`.

`GaloisRepresentation.IsContinuous`, the condition defining `Objects K L`, is by definition
continuity of the action for the module topology on the endomorphisms of the carrier. That is
the hypothesis of the general theorem, so `A.property` supplies it.

The general theorem returns `B` with a carrier in the same universe `uV` and continuous in the
same sense, hence an element of `Objects K L`. Its other four properties are the remaining
conclusions of the statement: the statement's `characteristicPolynomial` is by definition the
characteristic polynomial of the action.

`B` is the direct sum of the Jordan–Hölder factors of `A`, as explained in the documentation of
the general module. The hypothesis that `L` is a topological ring is not used.
