# Completing the inputs to finite local reciprocity

For `v : Langlands.Global.FinitePlace K`, `completionValuativeRel` and
`completionLocalField` equip the completion for the adic absolute value with
the valuative relation and local field structure used by NYLL's
`FinitePlaceArtin.Construction`. They are available as local instances for
the Library's arithmetic Hilbert symbol. The valuation comparison is the
comparison of norms in this completion.

`Langlands.KTheory.finitePlaceLocalArtinInput_units_map_algebraMap` says
that passing a global unit through the adic completion and then through
the local Artin input map gives its direct image in the absolute-value
completion. Apply the forward equivalence to both sides and use its
formula on the dense base field, `finitePlaceCompletionRingHom_coe`,
together with the formula for the adic embedding.
