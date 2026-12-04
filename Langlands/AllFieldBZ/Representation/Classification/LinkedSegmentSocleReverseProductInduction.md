# Induction for the overlapping linked pair

`linkedSegmentSocleReverseProductStructure_of` uses strong induction on
the ambient rank. It applies the supplied juxtaposed case when the
intersection is empty. For a nonempty intersection,
`Segment.Precedes.truncation` constructs the union and intersection,
preserves precedence after initial truncation, and identifies the new
union and optional intersection. The intersection is contained in the
union, so pairwise unlinked irreducibility applies to their socle product.
Segment socle existence constructs that product, and the quotient-map
proposition supplies a nonzero intertwiner to it.

The sum of the two cuspidal ranks is the order of the highest derivative
for both products. `HarmonicAnalysis.nonempty_unitaryAdditiveCharacter`
supplies the character used to form the derivatives. The highest-derivative
formula drops the last member of each segment and omits a singleton.
The original pair therefore gives two segments of smaller total rank.
The induction hypothesis describes their filtration. Uniqueness of the
replacement segments and
`SegmentProductDatum.nonempty_iso_of_ofFn_segments_eq` identify its top
factor with the derivative of the union–intersection product.

Integral twist freeness and the overlapping endpoint inequalities allow
`nonjuxtaposedSegmentSocleDerivativeStrictMono` to send strict
subrepresentation containment to strict containment of derivative
images. This uses the segment-derivative formula. The derivative
filtration has a unique proper nonzero subspace whose representation is
inequivalent to the derivative of the quotient. With these facts,
`FunctorLengthTwo.lengthTwo_of_strictMono` gives the filtration of the
original product by the kernel of the intertwiner, including simplicity,
inequivalence and uniqueness of its middle subspace.

This is the rank induction of Zelevinsky's Proposition 4.6, step (3),
printed p. 186, using the constituent-level result of Proposition 4.3,
printed p. 184. The retained source is `zelevinsky-1980-induced-ii` with
SHA-256 `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[Zelevinsky, *Induced representations of reductive p-adic groups II*](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/).
