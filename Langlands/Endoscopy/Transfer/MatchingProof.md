# Changing the normalization of matching

`matching` proves `MatchingStatement` from `Langlands.Endoscopy.Transfer.Matching`.
The argument compares both sides on the same Haar data. It applies to each test pair
and then to the quantifiers defining existence of matches.

## The discriminant in a stable class

Factor $1-a=gf$ with $f$ surjective and $g$ injective. Then
$\ker(1-a)=\ker f$, and $f$ identifies the induced endomorphism of the quotient
with $fg$. Thus the moving determinant equals $\det(fg)$. Take $f$ to be the
quotient map and $g$ the resulting embedding through the image of $1-a$.
After extension of scalars the surjection remains surjective, and a left inverse
of $g$ extends to a left inverse. The same computation now gives the scalar
extension formula by `LinearMap.det_baseChange`.

For the twisted adjoint differential the required intertwining on $1\otimes x$
follows from functoriality of Lie scalar extension and base change of inner
automorphisms. Over the algebraic closure a geometric conjugator intertwines
the two differentials by its inner automorphism. Equality of moving determinants
there descends by injectivity of the field map, before taking absolute values and
square roots. The auxiliary projection maps an upstairs conjugator to one
downstairs, so `geometricDiscriminant` applies to projected points as well.

## The two rows

`matchingFinite` with `normClass` supplies finite transversals. Specializing
`stableCovariance` at the identity central element allows any stable transversal.
The projected discriminant calculation pulls the same square root out of every
summand. On the source side, replace just the selected transversal in the given
family and use `matchingCovariance` at the identity. The full-centralizer formula
of `matchingSum` then gives the required coefficient term by term. Multiplying
the raw coefficient by the target square root cancels the denominator of
$\Delta_{\mathrm{IV}}$ and leaves the source square root and the twist multiplier.
These finite-sum calculations also hold for an empty source transversal.

The two normalized rows therefore have a common nonzero multiplier by
`Auxiliary.discriminant_ne_zero`. Cancellation gives the converse for every
pair of transversals. Applying the equivalence under the test quantifiers
finishes the proof.
