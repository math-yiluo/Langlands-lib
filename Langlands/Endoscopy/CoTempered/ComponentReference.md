# A reference piece from a fixed orbit

For the component trace calculation in the single-piece case of AGIKMS
Appendix B, the pieces away from the longest representative serve only
to compare terms of opposite sign. This internal construction obtains a
piece from one occurrence in the actual support filtration.

`Support.Realized` asserts admissibility of the induction of the
coinvariants of a support model together with existence of an operator.
At each argument, the value of the original function at the transformed
argument and that of its image must be represented by a common vector
and its image under the operator on the support model.

`realized_of_grade` starts with admissibility of the original induced
term. Each induced grade is admissible by passage to a subrepresentation
and a quotient. `InducedGrades.equiv_action` gives the formula on
values of the graded operator. The equivalence `compareGrade` identifies
the inducing coefficient with the coinvariants of the support model.
Lifting a function value via `gradeClass_surjective` gives the common
representative in the condition above.

`exists_presented` uses induction in stages and a compact comparison on
the Levi. Evaluation at the identity in the compact comparison gives the
value of the function in the direct induction. Applying this formula to
the two representatives transports the operator as well.

`StableCell.reference` applies these arguments to a fixed orbit of an
ordered double-coset filtration. It uses the given realization of the
original representation as an induction with the specified outside
action, compactness of the two indicated quotients, the compact subgroup
condition on the radical, the refined subgroup identities, and the stable
cell data. `StableCell.comparison` gives the required compact comparison.
The result is an admissible piece with a direct presentation, usable in
`StableCell.Agrees.presented` for other occurrences of the cell.
