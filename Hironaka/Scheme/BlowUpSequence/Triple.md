# The transforms of a triple and the triples induced along a sequence

Module `Hironaka.Scheme.BlowUpSequence.Triple`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a blow-up sequence on a locally Noetherian scheme, `isProper_stageMap` proves properness of the map from every stage back to the base, using properness of each blow-up and closure under composition. It gives `Scheme.BlowUpSequence.isProper_composite` at the final stage.

Over a characteristic-zero field, on a smooth ambient scheme of fixed relative dimension, `IsOrderSeq.isSnc_totalTransformSeq` and `IsOrderGeSeq.isSnc_totalTransformSeq` preserve an initial SNC family at each stage. Induction uses smoothness of the center and the SNC condition of the center with the current family, then applies the one-step SNC theorem.

The constructions `Triple.transform` and `Triple.induced` use weak transforms of the ideal for an exact-order blow-up and a stage of an exact-order sequence, respectively. Their marked counterparts `MarkedTriple.transform` and `MarkedTriple.induced` use the marked transforms π_*^{-1}(I, m) at the triple's mark m, under the order-at-least-m conditions, and keep the mark. In both cases the divisor family is replaced by its total transform; smoothness, properness of the stage map and nonvanishing of the transformed ideal supply the required triple data.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Triple.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
