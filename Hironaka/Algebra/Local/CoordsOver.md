# Coordinate derivations over the coefficient field

Module `Hironaka.Algebra.Local.CoordsOver`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For regular coordinates c on a regular local ℚ-algebra R with a k-algebra structure, `IsLocalRing.RegularCoords.IsLinearOver` means that the coordinate derivations kill the image of k. The Leibniz rule then makes them k-derivations (`IsLocalRing.RegularCoords.pderivOver`). Spanning the ℚ-derivations implies spanning the k-derivations (`IsLocalRing.RegularCoords.SpansDerivations.of_rat`); the results below assume only the weaker spanning over k.

If the coordinate derivations are k-linear and span the k-derivations, `IsLocalRing.RegularCoords.changeCoordsOfLinearSpans` constructs coordinates dual to any new generating tuple of the same length. The transported commutators vanish on that tuple and therefore vanish by the transported spanning formula. Both k-linearity and spanning survive the change and reindexing. An element of order one can be the first parameter with first derivative 1; when ord I = m ≥ 1 the file obtains such an element of the maximal-contact ideal (`IsLocalRing.RegularCoords.exists_maximalContact_over`).

For a characteristic-zero field K, the standard coordinates on K⟦X⟧ are K-linear (`IsLocalRing.mvPowerSeries_isLinearOver`) and span the K-derivations (`IsLocalRing.mvPowerSeries_spansDerivations`). The spanning formula holds on polynomials by Leibniz; a K-derivation lowers the power of the maximal ideal by at most one, so truncating a series gives the formula modulo every power of the maximal ideal, and Krull's intersection theorem gives equality.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/CoordsOver.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
