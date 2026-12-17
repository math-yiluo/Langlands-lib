# Generic regularity on an extended formal disc

`FormalDisc.extend_preimage_ne_bot` derives a consequence of the definition
in `Langlands.Ngo.Hitchin.Jet`. On a smooth geometrically connected curve
of relative dimension one, a formal disc extended along any field embedding
meets every nonempty open of the extended curve. No algebraic closure or
choice of uniformizer on the curve is needed.

The closed point of the disc gives a section of the curve over the ground
field of the disc, hence a closed immersion. If the whole disc mapped into
this point, reducedness of the power series ring would give a factorization
through the section. Composing with the structure map identifies the factor
with the map induced by constant series. The length-two truncation is a
closed immersion by hypothesis, so the map from the field to the truncated
series ring would be surjective. The linear coefficient of the class of the
variable rules this out.

The map of discs induced by the field embedding has dense image because
the coefficientwise ring map is injective. If the extended disc had singleton
image, projecting to the original curve would map this dense image into the
original closed point. Closedness would then contradict the preceding step.

The extended curve is integral by smoothness and geometric connectedness,
and has dimension at most one. Every point outside a nonempty open is
closed, by `Stacks.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset`.
If the generic point of the extended disc mapped outside the open, all its
specializations would have the same image. This contradicts nonconstancy.

`FormalDisc.extend_pointSection_ne_bot` applies the result to a family of
parameters generically regular over its entire base. Pullback compatibility
of `genericallyRegular` gives a nonempty regular open on the curve over
the parameter field. The preceding lemma shows that its inverse image on
the extended disc is nonempty. For the regular Hitchin base one takes
`regularInclusion` and `genericallyRegular_regularParameter`.
