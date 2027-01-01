# Reductive integral models of unramified groups

`Langlands.Stabilization.Conventions.UnramifiedModelStatement` states the
local existence result used to choose integral levels at unramified places.
Let $K$ be a nonarchimedean local field in `Type`, with its valuation and
topology, and let $G$ be a group scheme over $K$. Assume `groupUnramified G`
in the sense of `Langlands.Stabilization.Conventions.Hyperspecial`.
Thus $G$ is quasi-split over $K$ and has a split maximal torus after
extension to the inertia fixed field. The conclusion is the existence of
an integral model of $G$ over the valuation ring of $K$ whose group is
reductive. The model includes an identification of its generic fibre with
$G$. There is no restriction on residue characteristic.

This is the model hypothesis of
`Langlands.Stabilization.Geometric.Descent.PureFamily.global_of_local_inputs`
written as a separate local assertion. It supplies a model even at a place
where a given arithmetic model over a localization of the number field's
integers need not be defined. No pinning or subgroup is prescribed in the
conclusion.
