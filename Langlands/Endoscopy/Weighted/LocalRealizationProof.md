# Realizing the local towers

`localRealization` proves `LocalRealizationStatement` by applying
`InducedLieDiagram.LocalData.realize` once in each field.

Fix a regular toral representative of each initial parameter. At the initial
node take the rational class of the identity transporter and its chosen
representative in the local family. Apply `localStabilizerChart` using
`weylUnitCentralizer` for the Levi pinning. By `ParameterRestriction.chart`,
its torus has a chart in the original coordinates at the fixed point.

For each node and each ordinary class there, the same construction yields
a chart at that very point. `ToralChart.existsUnique_iso` now identifies
the initial torus with this Levi centralizer over the ground field. Here
regularity and the unit Weyl order are used on the original datum. The
last conclusion of `localStabilizerChart` gives the topological group
isomorphism to the ambient rational stabilizer.

The groups of points are Hausdorff, their model Haar measures are regular,
and triviality of the modular character of a connected reductive group gives
right invariance. This completes each realization with its given standard
families. The common diagram, frames, integral families and quasi-split Levi
groups, together with `weylUnitCentralizer`, give the required witnesses
for `LocalInducedModels`.
