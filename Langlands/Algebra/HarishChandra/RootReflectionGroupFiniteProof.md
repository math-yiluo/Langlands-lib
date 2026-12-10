# Finiteness of the root reflection group

For a normalized root triple \(e,f,h_\alpha\), the rank-one formula
\(\exp(\operatorname{ad}e)\exp(-\operatorname{ad}f)\exp(\operatorname{ad}e)\)
acts on the abelian subalgebra by \(y\mapsto y-\alpha(y)h_\alpha\).
`exists_reflection_lieEquiv` uses Mathlib's exponential of a nilpotent
derivation. The triple relations truncate the series on the vectors
needed for the computation after the quadratic term.

The dual action permutes the roots because the lift conjugates the adjoint
action on the ambient Lie algebra. The difference between the action on the
abelian subalgebra and the identity belongs to the derived ideal, first for
each generator by \(h_\alpha=[e,f]\), then for every group element by closure.
An element fixing every root has this difference in the common kernel of the
roots. Induction over the adjoint weight-space sum puts the difference in the
center, whose intersection with the derived ideal is zero by
`isCompl_center_derived_of_radical_eq_center`. Finally, the ordinary roots
inject into Mathlib's finite type of generalized weights. This proves
`rootReflectionGroupFinite`.

The rank-one construction follows Humphreys, *Introduction to Lie Algebras
and Representation Theory* (1972), §7.2, pp. 32–33. The faithful action on the
finite root set implements the finiteness argument of §9.2, pp. 43–44,
with the center and derived-ideal decomposition accounting for the
reductive setting.
