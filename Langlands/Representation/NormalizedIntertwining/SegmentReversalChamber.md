# Common chamber for normalized segment reversal

The segment reversal in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
Annales scientifiques de l'École normale supérieure 22 (1989), §§I.8 and
I.11, reverses each segment. Every inversion of the simultaneous reversal
uses two occurrences from the same segment, so the common shift of that
segment cancels in their difference.

`exists_segmentReversal_value_eq_on_open` takes a full list of offsets and
restricts it to each segment by `segmentOffsetProjection`. A common dominant
chamber with large real differences satisfies the convergence inequalities
for every unnormalized integral. Each projection is surjective, so the
local presentation denominators and normalizing numerators have dense open
nonvanishing loci in the full parameter space. The simultaneous
presentation denominator also has a dense open nonvanishing locus, since
its parameter is a translation of the full offset vector.

On the intersection with the convergence chamber, regularity and
nonvanishing allow division in the normalization identities.
`segmentReversal_normalized_inStages` identifies the resulting simultaneous
value with the map induced by the local values.
