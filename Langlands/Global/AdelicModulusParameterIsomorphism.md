# Modulus parameters under group-scheme isomorphisms

Let \(e:H\simeq G\) be an isomorphism of affine finite-type group
schemes over a field. It intertwines conjugation on every test algebra.
`characterRestrict_adjointDeterminantCharacter_iso` applies the
determinant-character comparison to the two conjugation actions and
the induced isomorphism of their Lie kernels. It identifies the
pullback of \(\det(\operatorname{Ad}_G)\) with
\(\det(\operatorname{Ad}_H)\).

`ModulusParameterIsomorphismStatement` and
`modulusParameterIsomorphism` express the consequence for the
parameters of universe-zero groups. The modulus parameter and its
half are the complex tensors with this character. Character
pullback acts on the character factor, so it preserves both
parameters under the isomorphism. In the adelic setting,
`parameterPower_pullback` then identifies their values at a point
and its image by \(e\).

The comparison uses the actual determinant character independent of
coordinates. This is the character used for the adelic half-modulus
normalization in Lapid, *On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, §2, printed p. 311.
