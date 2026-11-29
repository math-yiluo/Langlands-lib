# Comparing adelic complements by their local charts

## Setting

Let `F` be a number field and let `G` and `H` be affine group schemes over `F` that are
locally of finite type. Fix places of `F` given by an embedding `j : I ↪ Place F`. The
complements `C ⊆ G(𝔸_F)` and `D ⊆ H(𝔸_F)` are the subgroups `finiteFactorComplement`
of actual adelic points whose component at every selected place `j a` is the identity.

The data are the following.

- At every unselected place `v`, a local chart `e v : G(F_v) ≃ H(F_v)`. Each chart is
  an isomorphism of topological groups.
- At every finite place `p`, designated subgroups `U p ⊆ G(F_p)` and `V p ⊆ H(F_p)`.
  When `p` is unselected, the chart identifies them: `e p g ∈ V p` if and only if
  `g ∈ U p`.
- Both families are open, so every `U p` and every `V p` is an open subgroup.
- Both families satisfy almost-everywhere membership: every adelic point of `G` has its
  component at `p` in `U p` for all but finitely many finite places `p`, and likewise
  for `H` and `V`.
- Both families satisfy uniform integrality. The families extended by the full local
  group at the archimedean places (`extendFinite`) are uniformly integral
  (`IsUniformlyIntegral`): for each regular function and almost every finite place `p`,
  all its values on `U p`, respectively `V p`, are integral at `p`.

## The equivalence

`complementEquiv` is an isomorphism of topological groups `C ≃ D`. At every unselected
place it acts by the local chart (`atPlace_complementEquiv`). At each selected place
both sides have identity component.

## Construction and proof

Apply `e v` to the component of `g ∈ C` at each unselected place and put the identity at
each selected place. For the transported family, almost-everywhere membership of `g` and
the compatibility of the charts with the designated subgroups place the transported
components in `V p` for almost every `p`. Uniform integrality of `V` then makes the
family adelic, and the gluing of `AdelicGroupPoints` (`glue`, which uses affineness of
`H`) gives the point of `D`. Since adelic points are determined by their components, the
map is a homomorphism. The inverse charts give the inverse map in the same way.

For continuity, consider the subgroup of points of `G(𝔸_F)` whose components lie in
`U p` at every finite place. It is open by `isOpen_finiteIntegralSubgroup`, which uses
affineness and local finite type of `G`. On its intersection with `C`, the map factors
through the continuous product lift of `IsUniformlyIntegral` for `V`, so it is
continuous at the identity. A homomorphism of topological groups that is continuous at
the identity is continuous. The inverse is continuous by the same argument with `G` and
`H` exchanged.
