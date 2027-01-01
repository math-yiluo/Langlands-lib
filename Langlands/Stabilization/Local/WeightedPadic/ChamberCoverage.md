# Covering the parabolic charts of a fixed Levi

Let \(T\) be the common maximal split torus of the Levi and the ambient
group. A projected chamber frame maps the Levi flat \(a\) to fixed central
directions in the real cocharacter space of \(T\). `FullChamberFlat` asks
that every such direction lift to \(a\). In a model of the entire fixed
apartment this holds when \(a\) is the inverse image of the central
directions. This condition allows us to read the defining cocharacter of
any chart in the same coordinates.

## From a chart to a chamber

Suppose that a chart has the given inclusion on rational Levi points.
Density gives equality of the Levi maps by `leviMap_eq`.
`leviApartmentExtension` supplies a fixed cocharacter \(\zeta\) defining
the chart, whose centralizer is the given Levi. The roots of the Levi are
exactly the ambient roots pairing to zero with \(\zeta\), by
`relativeRoots_centralizer_factor`. Thus \(1\otimes\zeta\) is central
in the real apartment and lifts to \(z\in a\).

Every apartment root vanishing at \(z\) comes from a Levi root, so it
vanishes on the whole flat. This proves regularity on the flat. The signs
of the pairings with \(\zeta\) now identify the chamber at \(z\), proving
`ProjectedChambers.chamber_of_chart`.

## From a chamber to the Levi

For a cocharacter realizing the positive roots of an open chamber,
apply the sign test to both \(\alpha\) and \(-\alpha\). The pairing
vanishes exactly when the corresponding apartment root vanishes at a
regular point of that chamber, equivalently when its restriction to
\(a\) is zero. Hence the cocharacter and the one obtained from the
original chart have the same zero roots. Applying
`dynamicCentralizer_le_of_root_zero_imp` in both directions identifies
their centralizer functors. This gives `ProjectedChambers.centralizer`.

Finally, for any family of dynamic parabolic models realizing the chamber
signs, `iso_of_signs` identifies the model in the chart's chamber with
the chart over the ambient group. This proves `covers` using just equality
of the Levi point inclusions. For the original chart, `points_eq` then
identifies the unipotent radicals on rational points, giving `baseRadical`.
