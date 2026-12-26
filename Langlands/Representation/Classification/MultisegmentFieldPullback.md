# Field automorphisms of segments and Langlands heads

Let `K` be a `p`-adic field with its canonical topology and `e` an automorphism of `K`
over `ℚ_p`. Applying `e` entrywise gives a topological group automorphism
`canonicalGLFieldEquiv e r` of `GL_r(K)`; pulling a smooth representation back along it
is transport of structure. This module shows that the Langlands classification of
smooth representations by multisegments (Bernstein and Zelevinsky; Zelevinsky,
*Induced representations of reductive p-adic groups II*, Ann. Sci. ÉNS 13 (1980),
in the Langlands-quotient form) is compatible with this transport: the main theorem
`isLanglandsHead_fieldPullback` says that if `π` is a Langlands head of the multisegment
`a`, then the pullback of `π` along `e` is a Langlands head of the multisegment obtained
by pulling back every segment of `a` along `e`.

## Characters and twists

The norm `|det g|` is unchanged by `e`, because `det` commutes with the entrywise map
and the normalized absolute value of `K` is invariant under field automorphisms
(`PadicField.CanonicalTransport.normalizedAbs_map`); this is
`determinantNorm_canonicalGLFieldEquiv`. Hence the characters `|det|^s` are invariant
(`determinantPowerCharacter_comp_canonicalGLFieldEquiv`), and pulling back a
`|det|^s`-twist is the `|det|^s`-twist of the pullback
(`twist_comp_canonicalGLFieldEquiv`).

## Segments

`classFieldPullback e r` is the pullback of supercuspidal classes of `GL_r(K)` along
`e` (the Library's `SupercuspidalClass.fieldPullback`). It commutes with the twists
`ν^s` (`classFieldPullback_realPowerTwist`, from the previous paragraph), is inverted by
`e⁻¹` (`classFieldPullback_symm`) and sends the class of a supercuspidal representation
to the class of its pullback (`classFieldPullback_isoClass`). After these three facts
the definition is made irreducible, since unfolding it never helps and makes unification
of segments very slow.

A cuspidal datum (rank and supercuspidal class) and a segment (base datum and length)
are pulled back by pulling back the class: `cuspidalFieldPullback`,
`segmentFieldPullback`. These maps are injective, inverted by `e⁻¹`, commute with
twists, carry the members and the support of a segment to those of the pulled-back
segment, and preserve the precedence relation in both directions
(`precedes_segmentFieldPullback`, `precedes_of_segmentFieldPullback`): the defining
conditions of precedence (linkage: neither support contains the other and their union
is again a segment support; and the base of the second segment is a twist `ν^k`,
`k > 0` an integer, of the base of the first) are all expressed through supports and
twists, and the pullback of supports is the image under an injective map.

## Irreducible heads of induced representations

`isIrreducibleHead_productFieldPullback` is the key step. If `π` is the irreducible
head of the normalized product induction `i(X_1, …, X_r)` along a block shape `B`, then
the pullback of `π` along `e` is the irreducible head of `i(e^*X_1, …, e^*X_r)`. The
proof pulls back the head statement along the group automorphism
(`IsIrreducibleHead.comp_mulEquiv`), which gives the irreducible head of the pullback
of `i(X_1, …, X_r)`, and then replaces that pullback by `i(e^*X_1, …, e^*X_r)` through
the Library's equivalence `PadicField.canonicalNormalizedProductInducedFieldEquiv`
(field transport of normalized parabolic induction) using `IsIrreducibleHead.of_equiv`.
Elaborating the final definitional identification of the induction functor's object
needs a raised heartbeat limit.

For a segment `Δ = [A, νA, …, ν^{m-1}A]`, the block factors of the pulled-back
representative are the pullbacks of the block factors (`segmentFactors_fieldPullback`,
from the twist compatibility), so the key step gives
`isIrreducibleHead_segmentInduced_fieldPullback`, and with
`classFieldPullback_isoClass` the pullback of a segment head of `Δ` is a segment head of
the pulled-back segment (`isSegmentHead_fieldPullback`).

## Segment product data and Langlands heads

`datumFieldPullback` pulls back every segment and every block of a segment product
datum. It has the same block shape, its multisegment is the image of the original one
under `segmentFieldPullback` (`multisegment_datumFieldPullback`), and it is
precedence-ordered when the original is (`isPrecedenceOrdered_datumFieldPullback`,
using that pulled-back precedence reflects precedence). Its induced representation
receives the irreducible head of the pullback (`isIrreducibleHead_datumFieldPullback`:
the key step, then `SegmentProductDatum.inducedEquivOfShape` to match the datum's
induced representation with the product induction along its shape). Combining these
facts with `isSegmentHead_fieldPullback` blockwise gives
`isLanglandsHead_fieldPullback`.
