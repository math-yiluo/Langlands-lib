# Admissible Hilbert models of Harish-Chandra translations

`HilbertRepresentation.IsAdmissibleModelFor` asserts admissibility of the Hilbert
action and equivalence of its canonical Harish-Chandra module to the given module.

`GKModule.exists_admissibleHilbertModel_of_injectiveIntertwiner` realizes an algebraic
submodule of an admissible Hilbert Harish-Chandra module on the Hilbert closure of its
image. The Harish-Chandra embedding of the closed subrepresentation has the same image
as the original algebraic embedding, so the two modules are equivalent.

`GKModule.exists_admissibleHilbertModel_of_surjectiveIntertwiner` realizes an algebraic
quotient by taking the Hilbert quotient by the closure of its kernel. The two
Harish-Chandra quotient maps have the same kernel and are surjective.

`GKModule.exists_admissibleHilbertModel_translation` identifies the algebraic tensor
product with the Harish-Chandra module of the Hilbert tensor product, using the
finite-dimensional coordinates of the second factor. The inclusion of the joint
generalized eigenspace then yields an admissible Hilbert representation on its closure
with continuous group action.

The closure and quotient argument uses `HilbertSubquotient`, which formalizes the
realizations in Knapp, *Representation Theory of Semisimple Groups* (1986),
Corollary 8.10. The translation construction applies that argument to the joint
generalized central eigenspace in the tensoring functor of Chapter X, §9.
