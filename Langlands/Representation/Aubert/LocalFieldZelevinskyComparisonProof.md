# Adjusted Aubert duality and Zelevinsky’s involution over local fields

`localFieldZelevinskyComparison` proves
`LocalFieldZelevinskyComparisonStatement.{u,v}` for every `LocalFieldData`.
The comparison is on the direct sum of the finite-length exact Grothendieck
groups of smooth complex representations of `GLₙ(F)` for all `n ≥ 0`.
The representation carrier universe is `max (u + 1) v` for a field in
universe `u`. The algebraic argument in Aubert, Theorem 2.3, uses the
monomial spanning consequence of Zelevinsky, Corollary 7.5. Zelevinsky §9.12
characterizes the endomorphism by its values on the segment socle classes,
using the special heads of §9.1.

`localFieldGradedAdjustedMultiplicativity` supplies the exactness witnesses
for the product and operator, together with the unit and product laws.
`localFieldGradedAdjustedInvolutivity` gives the composition identity for
the adjusted operator. The two families of parabolic exactness witnesses
are definitionally equal by proof irrelevance, so `LinearMap.congr_fun`
gives pointwise involutivity for the operator formed with the multiplicativity
witnesses.

For an actual segment socle and any of its segment's special heads, the
comparison reduces the operator on the homogeneous inclusion of the socle
class by `gradedAdjustedOperator_homogeneous`. The forward support-adjusted
class identity in `localFieldSegmentExchange` then gives the homogeneous
inclusion of the head class. The exchange proof compares the full
normalized Jacquet classes on the uniform Levi, then detects equality on
the constituent support of the segment induction.
[Segment exchange proof](LocalFieldSegmentExchangeProof.md)

`AllFieldBZ.Classification.segmentHeadExistence` supplies an irreducible head
for every segment at the carrier universe. Its irreducibility ensures finite
length by `SmoothRep.hasFiniteLength_of_isIrreducible`.
[Segment head existence proof](../../AllFieldBZ/Representation/Classification/SegmentHeadExistenceProof.md)

If two endomorphisms both realize the exchange, their values on a segment
socle generator agree by choosing the same actual head and taking its class.
Induction on the list of factors extends agreement to every segment socle
monomial. The empty list uses preservation of the trivial line in rank zero,
and the cons step uses preservation of the binary induction product.
`localFieldSegmentMonomialSpanning`, applied at `max (u + 1) v`, identifies the
integer span with the whole group. `LinearMap.ext_on` then gives equality of the
endomorphisms. The argument uses only the spanning clause of Zelevinsky's
Corollary 7.5, not the algebraic independence of the segment classes.

The spanning result uses multisegment socle exhaustion and triangularity from
successive highest derivatives to express each irreducible class as an
integral linear combination of segment monomials.
[Segment monomial spanning proof](LocalFieldSegmentMonomialSpanningProof.md)

## Sources

Aubert's Theorem 2.3 is on printed p. 2185 of `aubert-1995-duality` with
SHA-256 `57af9c46769f6edd8e142ddaf465e89acfa2f2147db222d26879a28a06df9693`.
[Aubert (1995)](https://www.jstor.org/stable/2154931)

Zelevinsky's Corollary 7.5 and §§9.1 and 9.12 are on printed pp. 193, 197
and 201 of `zelevinsky-1980-induced-ii` with
SHA-256 `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[Zelevinsky (1980)](https://numdam.org/articles/10.24033/asens.1379/)
