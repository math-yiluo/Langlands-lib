# Infinitesimal characters of irreducible Harish-Chandra modules

`GKModule.irreducibleGKInfinitesimalCharacter` gives a character of the center
of the complex enveloping algebra acting on an irreducible Harish-Chandra
module for a group of inner type. The countable-dimensional Schur argument
is the one in Wallach, *Real Reductive Groups I* (1988), §3.3.2, printed p. 80.
In inner type the adjoint action fixes every element of the enveloping center
by Wallach, §3.4.1, printed p. 82.

An irreducible Harish-Chandra module is finitely generated over the
enveloping algebra. Words in a finite Lie algebra basis span that algebra,
so the module is a quotient of a finite product of countable-dimensional
complex spaces. It is simple as a module for the operator algebra generated
by its compact and Lie actions. Each central element acts by an operator
commuting with those generators, so countable-dimensional Schur's lemma
makes that operator a scalar. The scalar map is injective on a nonzero
module, and its inverse on the range yields the algebra character.

Given `CentralCharacterAdmissibilityStatement`, the resulting character
and finite generation imply admissibility, as in Wallach, §§3.4.7–8,
printed pp. 84–85.
