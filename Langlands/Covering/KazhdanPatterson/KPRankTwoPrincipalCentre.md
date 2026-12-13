# Central characters in rank-two principal series transfer

`KPPrincipalSeriesCharacter.rankTwoAmbientCharacter` restricts the
central character of the inducing representation of the covered torus
to the centre of the full cover. Every ambient central element lies in
the torus preimage and commutes with it. The scalar action on the torus
representation therefore extends to the normalized induction by
`kpNormalizedInduction_hasCentralCharacter`.

For the untwisted torus law the restriction on the lift of the scalar
$z^n$ is the product of the two coordinate parameters evaluated at $z$.
Indeed, the lift is the torus power section for the constant pair
$(z,z)$, so `rankTwoParameter_mul` applies. When the symbol is skew and
its radical consists of the $n$-th powers, agreement there and on the
coefficient group determines the full central character by
`rankTwo_centralCharacter_existsUnique`. This gives
`rankTwoAmbientCharacter_eq`.

On the ordinary side `rankTwoLinearPrincipal_scalar` proves the product
formula for arbitrary inducing pairs. It computes the scalar action on
each character line by the rank-one determinant, then uses preservation
of the product scalar character by normalized induction.
