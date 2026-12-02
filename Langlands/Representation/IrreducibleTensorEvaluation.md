# Evaluation on the multiplicity space of a finite irreducible representation

For representations `α` and `β` of a monoid, `intertwinerTensorEvaluation`
sends a pure tensor `T ⊗ e` of an intertwiner from `α` to `β` and a source
vector to `T(e)`. If `α` is finite-dimensional and irreducible over an
algebraically closed field, evaluation is injective.

Burnside surjectivity for the simple monoid-algebra module gives every
linear endomorphism of the source as an algebra action. In a source basis,
apply the endomorphism sending one basis vector to a fixed nonzero `e` and
all the others to zero. Evaluation commutes with the algebra action, so
this tests the corresponding coordinate in the tensor. An intertwiner
from an irreducible representation is injective or zero, hence its value
at `e` determines it. All tensor coordinates are therefore detected.
This is the multiplicity-space construction derived from
`SandwichDimensionBound.action_surjective`, the Schur and Jacobson density
form of Burnside surjectivity.
