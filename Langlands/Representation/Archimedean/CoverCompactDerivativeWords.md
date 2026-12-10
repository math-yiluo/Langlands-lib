# Mixed derivative words on compact covering subgroups

A function smooth along the right translations has a family of continuous right
word derivatives. The compact translation criterion promotes each pointwise
derivative to a derivative in the supremum norm.

`coverCompactMixedDerivative` applies a word of left derivatives to each member
of this right derivative family. At each left step it uses the adjoint
coefficient formula of `CoverCompactLeftDerivative`. The commutation theorem of
`CompactMixedTranslationDerivative` proves inductively that right
differentiation of each such function adds the direction to the right word.
The basis formula then adds a direction to the left word. The two formulas give
all the mixed derivatives in the supremum norm.

`exists_norm_coverCompactMixedDerivative_le` bounds each fixed left word by the
sum of finitely many right word norms of the same length, applied to the given
right derivative. At each step the finite set of right directions is enlarged
by appending the basis directions to the words from the preceding estimate.
