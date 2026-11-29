# Transport of the distinguished adjoint coefficient

`adjointEta_baseChange` identifies the distinguished adjoint coefficient of an included algebra element with the scalar image of its original coefficient. The commutator on pure tensors gives the scalar extension of the original adjoint endomorphism. Scalar extension preserves both the characteristic polynomial by coefficient extension and the Lie rank.

`adjointEta_algEquiv` proves `RegularDiscriminantTransportStatement F A B`: over an infinite field `F`, every algebra equivalence between finite-dimensional `F`-algebras `A` and `B` preserves this coefficient at every element. The infinite-field hypothesis is part of the named proposition; it supplies a regular element in each algebra. Such an equivalence preserves the adjoint characteristic polynomial. Comparing the inequalities for the generic rank at a regular element in each of the two algebras gives equality of the ranks, and hence equality of the distinguished coefficients. These transport identities express the behavior of the adjoint discriminant defined in the introduction of Harish-Chandra, *Admissible Invariant Distributions on Reductive p-adic Groups*.

`RegularDiscriminantTransportProperty` gives the underlying proposition before the additional typeclass hypotheses of `RegularDiscriminantTransportStatement` are imposed.
