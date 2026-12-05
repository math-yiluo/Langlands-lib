# Smoothness from a parametrized tangent space

The theorem `exists_isStandardSmoothOfRelativeDimension_away_vanishing` gives a
principal neighborhood of a point on which an affine quotient is standard smooth
of relative dimension `d`. The ambient algebra is standard smooth of dimension
`N`. The theorem takes a `d`-parameter differentiable family of evaluations along
which the ideal vanishes near the distinguished parameter. Differentiating the
evaluations must give every point derivation that annihilates the ideal, and the
family must have `d` regular evaluations whose joint derivative is invertible.

The proof of `reducedSubmanifoldSmooth` uses this criterion to pass from the
tangent-space comparison to smoothness of the localized quotient.

The Kähler differential module is free of rank `N`, so the derivations into the
point field form an `N`-dimensional complex vector space. The regular coordinates
make the derivative of the family injective and its image has dimension `d`.
The dual-pair lemma selects `N - d` elements of the ideal whose evaluations on
chosen derivations form the identity matrix and whose common annihilator is
the same as that of the ideal. The Jacobian criterion makes their quotient
standard smooth of dimension `d` after a first localization.

The evaluations extend to that quotient near the distinguished parameter.
Clearing denominators shows continuity for every extended evaluation. Any
point derivation of the quotient that annihilates the centered coordinate
functions restricts to a derivative along the family. The coordinate
derivative forces that parameter tangent to vanish. Clearing denominators
then gives the zero derivation on the quotient. Thus the centered coordinates
generate its cotangent space, and the Taylor vanishing lemma makes each element
of the original ideal zero after a further localization. Finitely many
generators give a single denominator. The localized quotient comparison
transfers standard smoothness to the original quotient on the resulting
principal neighborhood.
