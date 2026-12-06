# Derivations of the chart ring dual to the chart functions

Module `Hironaka.Scheme.Snc.ChartDerivations`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let x be a list of elements of a k-algebra R with k-derivations Dᵢ taking the Kronecker values on xⱼ. In the chart at xᵣ of the blow-up of the initial segment, `chartDer` extends those derivations to the localization and changes them to the chart coordinates. For i < r, multiply the extended Dᵢ by xᵣ. At r, add to Dᵣ the sum of the ratio coordinates times the corresponding extended Dᵢ for i < r. The later derivations are unchanged. The quotient rule gives the Kronecker values on the new coordinates.

The derivations preserve the chart subalgebra by checking its generators and using Leibniz, giving `chartRingDer`. At a prime with regular local chart ring, `exists_span_eq_maximalIdeal_extend_chartYR` extends the chart coordinates that lie in the localized maximal ideal to a regular system of parameters there. The localized dual derivations prove independence of these coordinates in the cotangent space; extending the classes to a basis and lifting yields the required parameter system. Coordinates that are units in that local ring are not included.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/ChartDerivations.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
