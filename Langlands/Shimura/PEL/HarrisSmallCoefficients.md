# The coefficient representation on a small Harris presentation

The functor-of-points description of algebraic representations in
`Coefficients.Algebraic` allows pullback along an involution-preserving
algebra equivalence. After extending scalars to a test algebra, the induced
point isomorphism commutes with change of coefficients. Precomposing each
action with this point isomorphism preserves naturality.

The two scalar extensions in the real coefficient action commute with the
isomorphism by their formulas on pure tensors. The real actions therefore
agree on the same complex vector space at corresponding real points.
The pulled-back coefficient has the pulled-back central character.
Irreducibility over the complex numbers follows from the isomorphism on
complex points.

The Lie action is defined by the first-order points over the dual numbers
from `Coefficients.AlgebraicDifferential`. The algebra equivalence preserves
the first-order term and its scalar multiplier. The two actions on the
dual-number scalar extension agree on corresponding first-order points,
so projecting to the coefficient of the infinitesimal gives the Lie action
identity. The pure-tensor formulas identify this comparison with the
complexified real Lie algebra equivalence.
