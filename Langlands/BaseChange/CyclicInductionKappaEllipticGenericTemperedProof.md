# Temperedness of generic unitarizable representations with an elliptic κ-twisted trace

`Langlands.BaseChange.cyclicInductionKappaEllipticGenericTempered` proves
`CyclicInductionKappaEllipticGenericTemperedStatement.{u,v,uV}`. An irreducible admissible
generic unitarizable representation of `GL_{md}(F)` is tempered if its `κ`-twisted
distribution is nonzero on a Schwartz–Bruhat function supported in the regular elliptic set.
The proof over the base field treats every continuous character `κ : Fˣ →* Circle`, so it
applies to the norm-kernel character of both ramified and unramified cyclic extensions.

## Proof

1. Reindex `GL_{md}(F)` at the rank `r + 1` supplied by the genericity witness.
   `CharZeroLocalField.topologicalData` gives a p-adic presentation of `F` with its given
   carrier, valuation and topology. Lift the representation to the universe of the
   classification and transfer its genericity along the lift equivalence.
2. `genericSegmentProductExhaustion` identifies the lift with the full product of special
   heads of pairwise unlinked segments. The segments are precedence ordered, so
   `orderedSegmentSquareIntegrableConversion` gives an equivalent ordered product of
   essentially square-integrable blocks. `squareIntegrableEqualExponentGrouping` groups
   the blocks of equal real exponent. This gives a tempered Langlands datum whose full
   standard module is equivalent to the original representation. The rank is positive,
   so the datum has at least one block.
3. The continuous character `κ` has open kernel. Write `χ_j` for its determinant character
   on `GL_j(F)`. Bijectivity of a nonzero twisted endomorphism gives a `χ_{r+1}`-twisting
   equivalence. The standard module is irreducible, so the lifted representation is its
   Langlands head. Twisting the datum by `κ` keeps its shape and exponents and twists
   its head by `χ_{r+1}`. The two heads are equivalent. Uniqueness of regular Langlands
   data matches the blocks in order and supplies a `χ_j`-twisting equivalence on each
   block of rank `j`.
4. `exists_standardCharacterTrace_eq_familyTrace` transports the induced tensor product
   of the block equivalences to the standard module. If there are at least two blocks, a
   regular elliptic element cannot be conjugated into their parabolic. The test function
   therefore vanishes on all conjugates of elements of that parabolic.
   `twistedDistribution_smoothInduced_eq_zero_of_characterTwist` gives zero for the induced
   operator's trace. Transport the operator back to the original representation.
   Admissible Schur's lemma makes the given `κ`-intertwiner a scalar multiple of the
   transported operator, so its trace also vanishes. This contradicts the hypothesis.
5. `singleBlockStandard_isEssentiallyTempered` gives essential temperedness for the
   remaining one-block standard module and hence for the original representation.
   `unitarizableCentralCharacter` supplies its unitary central character. The positive-rank
   result `isTempered_of_essentiallyTempered_of_unitaryCentralCharacter` eliminates the
   real determinant exponent by evaluating at a scalar uniformizer.

Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean fields)*,
Duke Math. J. 78 (1995), §5.3, Lemma and Corollary 1 (pp. 151–152), derives essential
temperedness using the induced character support result in §4.6, Lemma 2 (p. 150).
The Lean proof uses generic segment classification and Langlands data uniqueness for the
block decomposition, and proves the needed support vanishing for the distribution on the
test function. [Statement and source comparison](CyclicInductionKappaEllipticGenericTemperedStatement.md)
