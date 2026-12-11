# Integrated action under induction in stages

The bounded Levi intertwiner factors through the closure of the range of a
finite tuple of compact derivative coordinates. Each coordinate of a
translated Levi restriction has a Bochner integral in the supremum norm.
The polynomial derivative bounds supply a common weighted majorant as the
evaluation point varies over the lifted compact subgroup of the Levi.

Evaluation in each tuple coordinate commutes with integration. The right
derivative formula for the integrated ambient section identifies the result
as the tuple of that section's Levi restriction. The continuous extension
of the Levi intertwiner to the closed range also commutes with integration.
This proves both integrability of the target orbit and the identity in
`refinedLeviCompactMap_integrated`.

The definition `refinedLeviFamilyQuotient` packages the resulting integrated
identity, the compact intertwiner and the normalized section maps. It takes
a fixed continuous linear right inverse of the compact map as input.

The construction combines the induction-in-stages map
`refinedLeviInducedMap` with
`iteratedRightDerivative_coverInducedSchwartzIntegral`. It supplies the
compatibility of integration with the quotient used in the reduction to
minimal principal series in Bernstein–Krötz, Theorem 11.6.
