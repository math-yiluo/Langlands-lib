# The affine charts of the blow-up: covers, membership and overlaps as sets

Module `Hironaka.Scheme.BlowUp.Glue.GlobalCharts`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For the global blowup, `blowUp.iUnion_range_chart` covers the preimage of a given affine open `U` by the ratio charts over `U`. `iUnion_range_chart_of_span_eq` permits any spanning set of the section ideal, by applying the affine chart cover before the open inclusion. `preimage_range_chart` describes a chart overlap as the basic open of the element `b/a` in the chart ring. If the point lies over `U`, `blowUp.mem_range_chart_iff` characterizes membership in the `a`-chart by whether the pullback germ of `a` generates the exceptional stalk ideal. The proof transports that ideal and germ through the open immersion of the affine blowup, where the stalk criterion is known.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Glue/GlobalCharts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
