# A scaled first-pair swap with a spectator block

The right bracketing of three blocks refines the leading coarse block into
the first two factors and leaves the third factor in a singleton. The
definitions `firstPairStageBlocks` and `firstPairStageParameter` give its
inner families and parameters.

`stagesFamily_value_factors` applies induction in stages to factorizations
of the inner values. The induced map of the composites equals the composite
of the two induced maps.

`exists_scaledFirstPairStage` uses the chosen scaled presentation of the
pair and a presentation for the identity permutation on the singleton. The
one-block induction equivalence identifies its source with the twisted
spectator. Consequently the flattened scaled value factors through the
product of the intermediate representation for the pair and that twisted
spectator. This is the outer swap in the two-stage refinement used to take
the residue in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
§I.6.2 (i), diagram (1).
