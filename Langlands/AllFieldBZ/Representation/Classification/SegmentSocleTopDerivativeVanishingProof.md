# Top derivative vanishing for the segment socle

`Langlands.AllFieldBZ.Classification.segmentSocleTopDerivativeVanishing`
proves `SegmentSocleTopDerivativeVanishingStatement.{uF,uV}`. Over any
nonarchimedean local field, let \(\Delta\) have length \(m\ge 2\) and cuspidal
rank \(r\). The derivative of order \(mr\) of its actual increasing-product
socle has a subsingleton carrier for every supplied unitary additive
character.

Choose a representative \(A\) of the beginning of \(\Delta\) from the socle
hypothesis. Write \(Z\) for the socle and \(P\) for the increasing normalized
product built from \(A\). The theorem `segmentHeadExistence` supplies an
irreducible head \(S\). The equivalence `segmentInducedIsoOfRepresented`
gives its quotient map \(q\colon P\to S\) over the same \(A\), and
`segmentOppositeEndpoints` gives an embedding of \(S\) into the decreasing
product.

In the decreasing product the exponents strictly decrease. If a later
factor were the determinant-norm twist of an earlier one, the lemma
`segment_member_injective` would force the later exponent to be one greater.
This verifies the order required by
`orderedCuspidalProductNoDegenerateSubmodules`. On restriction to the
mirabolic group, the image of the embedded head is a nonzero subrepresentation.
The order theorem gives its nonzero mirabolic top derivative, and
`RestrictionBridge.generalLinearDerivative_succ_obj_eq` and the
isomorphism onto the image give a nonzero top derivative of \(S\).
The theorem `cuspidalProductTopDerivativeLineEquiv` identifies the top
derivative of \(P\) with a complex line.

The theorem `segmentFullJacquet` identifies the normalized Jacquet modules
of \(Z\) and \(S\) along the \(m\) equal blocks with the increasing and
decreasing external tensors, respectively. Their separating block scalar
has block \(j\) equal to \(\varpi^{m^j} I_r\) for a uniformizer \(\varpi\).
The lemmas `exists_hasScalarCharacter` and `tensor_scalar` compute its
eigenvalue from the scalar character of \(A\). By `segmentScalar_injective`,
the identity and reversal permutations give different eigenvalues when
\(m\ge 2\). An equivariant isomorphism would preserve the eigenvalue
on a nonzero tensor, so \(Z\) and \(S\) are inequivalent. A nonzero
composite of the socle embedding \(j\colon Z\to P\) with \(q\) would be an
isomorphism by irreducibility. Hence \(q\circ j=0\).

By `generalLinearDerivativeExactness` the top derivative preserves the
injectivity of \(j\), the surjectivity of \(q\), and their zero composite.
The resulting surjection from the derivative line of \(P\) onto the nonzero
derivative of \(S\) is injective. Thus the image of the derivative of \(j\)
is zero, and its source is subsingleton.

The vanishing is Zelevinsky (1980), Lemma 3.9, printed p. 183, with the
derivative setup on pp. 182–183. The proof here uses equal-block Jacquet
restriction and the sufficient direction of Bernstein–Zelevinsky (1977),
Theorem 4.11, printed p. 456. [Zelevinsky (1980)](https://www.numdam.org/articles/10.24033/asens.1379/)

- `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`
- `bernstein-zelevinsky-1977-induced-i`, SHA-256
  `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`
