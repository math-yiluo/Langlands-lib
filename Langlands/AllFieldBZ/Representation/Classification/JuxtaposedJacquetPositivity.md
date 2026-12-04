# Nonzero uniform Jacquet modules of step quotients

This helper of the proof of
`Langlands.AllFieldBZ.Classification.JuxtaposedSegmentSocleReverseProductStructure`
(Zelevinsky 1980, Proposition 4.6, step (1), juxtaposed case) restates the
positivity results of
`Langlands.Representation.Classification.JuxtaposedJacquetPositivity`, proved
there for `p`-adic fields, for a nonarchimedean local field package. It supplies
the positivity hypothesis of `jacquetImage_strictMono` in
`JuxtaposedJacquetImage`: a nonzero step quotient has a nonzero Jacquet module
along the uniform shape.

Throughout, `C = BlockShape.uniform m r hr` and `σ` is a smooth representation
of its Levi subgroup `GL_r^m` that is quasicuspidal (`IsLeviQuasicuspidal`).

## Results

- `nontrivial_jacquet_of_isSubquotient`: every nonzero smooth subquotient `Q` of
  the normalized induction `i_C(σ)` has a nonzero normalized Jacquet module
  along `C`.
- `nontrivial_jacquet_stepQuotient`: if a representation `π`, with carrier in
  `Type (max uF uV)`, has an injective intertwining map into `i_C(σ)`, then for
  subrepresentations `X ≤ Y` of `π` with `Y / X` nonzero, the normalized Jacquet
  module of `stepQuotient X Y` along `C` is nonzero.

## Proofs

`nontrivial_jacquet_of_isSubquotient`: the published
`Langlands.AllFieldBZ.CuspidalSupport.minimalNonzeroJacquet` gives a shape `C'`
with `J_{C'}(Q)` nonzero and quasicuspidal. If the Levi of `C'` is associated to
that of `C`, the field-independent lemma
`Langlands.Classification.JuxtaposedShuffle.eq_uniform_of_levisAssociated`
gives `C' = C`, and the claim holds. Otherwise
`Langlands.AllFieldBZ.CuspidalSupport.normalizedJacquetSubquotient` makes
`J_{C'}(Q)` a subquotient of `J_{C'}(i_C σ)`, and
`Langlands.AllFieldBZ.CuspidalSupport.nonassociatedJacquetSubquotients` makes it
zero, a contradiction.

`nontrivial_jacquet_stepQuotient`: `π` is smooth as a subrepresentation of the
smooth induction, and so are `Y` and `Y / X`. Through `Y ↪ π ↪ i_C(σ)` and
`Y ↠ Y / X`, the quotient `Y / X` is a subquotient of `i_C(σ)`
(`SmoothRep.isSubquotient_iff_exists`). The previous result applies.

## Provenance

The minimal nonzero Jacquet module and the vanishing for nonassociated Levi
subgroups are Bernstein and Zelevinsky, *Induced representations of reductive
p-adic groups I* (1977), 2.14(1) and Corollary 2.13(b), as proved in the
Library. The
statements here are derived specializations to the uniform shape with no single
printed counterpart.
