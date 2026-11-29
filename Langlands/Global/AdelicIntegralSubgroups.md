# Open subgroups from almost-everywhere finite-place conditions

## The subgroup

Let `F` be a number field and `G` a group scheme over `F`. For every finite place `v`
let `U v` be a subgroup of the local point group `G(F_v)`, and let `S` be a finite set
of finite places. `finiteIntegralSubgroup F G U S` is the subgroup of the adelic point
group `G(𝔸_F)` consisting of the points `g` with `g_v ∈ U v` for every finite place
`v ∉ S`. It is the intersection of the preimages of the `U v` under the evaluation maps
`atPlace` at `v ∉ S`. The lemma `mem_finiteIntegralSubgroup` states this membership
criterion. The construction needs no further hypothesis on `G`.

## Openness

Suppose `G` is affine and locally of finite type over `F`. Suppose further that every
`U v` is open and that every adelic point `g` satisfies `g_v ∈ U v` for all but finitely
many finite places `v`. Then `isOpen_finiteIntegralSubgroup` states that the subgroup
`finiteIntegralSubgroup F G U ∅`, which imposes the condition at every finite place, is
open in `G(𝔸_F)`.

The two hypotheses on `G` supply the topology used in the proof. Affineness makes
`G(𝔸_F)` a Hausdorff topological group (`AdelicGroupPointTopology`). Local finite type
makes it locally compact. A locally compact Hausdorff space is a Baire space.

For each finite set `S`, the subgroup `finiteIntegralSubgroup F G U S` is closed,
because it is an intersection of preimages of open, hence closed, subgroups under
continuous maps. The almost-everywhere hypothesis says that these subgroups cover
`G(𝔸_F)`. There are countably many finite places and hence countably many finite sets
`S`. The Baire property therefore gives one `S` for which the subgroup has nonempty
interior, and such a subgroup is open. The subgroup with `S = ∅` is its intersection
with the finitely many open preimages of `U v` for `v ∈ S`, so it is open as well.
