# Compact open levels in the local product of a K-family

`KGroupAssembly.withLevels` is an internal construction using
[the local product](../../Stabilization/Geometric/LocalProduct.md) and
[the finite-place comparison](../../Stabilization/Geometric/ComponentLevels.md).
It takes a global K-family over a number field in universe zero, local
K-groups, localizations, a bijection of the global index set with the
product of the local index sets, and uniqueness of each finite-place
index. Choose a designated global index. For each global component
assume that its transported `ComponentLocalization.level` agrees with
that of the designated component at almost all finite places. The two
local indices can be written differently, so the comparison uses
heterogeneous equality. There is no singleton assumption at infinity.

At each finite place, `ModelLevel` means that the subgroup consists of
the integral points of a reductive model of the given local group, using
the valuation ring of the completion with `FiniteCompletion.valuativeRel`.
The construction chooses a subgroup by the following rule.

1. Keep the designated transported subgroup whenever it is a model level.
2. Otherwise, choose a model level if there is one.
3. If there is none, use van Dantzig's theorem for the locally profinite
   group of rational points.

In the first two cases compactness and openness follow from
`IntegralModel.isCompact_integralPoints_localField` and
`IntegralModel.isOpen_integralPoints_localField` for the same model.
The designated subgroup is a model level almost everywhere by
`ComponentLocalization.eventually_reductive_level`. Thus only finitely
many choices can change. `restricted` combines this fact with the
assumed almost-everywhere comparison for each component. Its image
criterion follows from `ComponentLocalization.restricted_level` by
intersecting cofinite sets. `KGroupAssembly.assemble` then supplies the
adelic models and the required specialization identities.

`integral_model` gives the model-level conclusion at **every** place where
a reductive model exists. [`IsUnramifiedGroup.of_iso`](AuxiliaryFamily.md) transports the
quasi-split condition and the split maximal torus over the maximal
unramified extension. The final theorem `exists_of_localizations` uses
these results to retain a prescribed representative, the isomorphism
condition on the global covers and the exact closure maps, with a model
level at every unramified finite place. It assumes the local implication
from unramifiedness to existence of a reductive model. It also retains
the family, localization, index and almost-everywhere comparison inputs
above. It does not construct the twists or prove the local implication.
