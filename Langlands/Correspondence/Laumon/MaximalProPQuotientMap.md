# Functoriality of maximal pro-`p` quotients

This module develops `maximalProPKernel` and `maximalProPQuotient` of
`Langlands.Correspondence.Laumon.ProPCoverComparison`. The maximal pro-`p` quotient `G(p)` is
the quotient of a topological group `G` by the intersection of its open normal subgroups with
`p`-group quotient (Katz 1986, (2.3.8), p. 97). Katz uses its functoriality and its action on
covers with `p`-group monodromy in the proof of Proposition (1.4.2), pp. 79–80.

## Kernel

- `mem_maximalProPKernel_iff` unfolds membership in `maximalProPKernel p G`.
- `maximalProPKernel_le`: the kernel lies in every open normal subgroup `U` with `G ⧸ U` a
  `p`-group.
- `isClosed_maximalProPKernel`: for a topological group the kernel is closed, as an intersection
  of open subgroups, which are closed.

## Functoriality

Let `ψ : G → H` be a continuous homomorphism. For an open normal subgroup `U` of `H` with `p`-group
quotient, the preimage `ψ⁻¹ U` is open and normal. The class of `a` in `G ⧸ ψ⁻¹ U` has a power
`a ^ p ^ k` in `ψ⁻¹ U` because `ψ a ^ p ^ k ∈ U`. Hence `maximalProPKernel_le_comap` holds:
`ψ` maps `maximalProPKernel p G` into `maximalProPKernel p H`.

- `maximalProPQuotientMap p ψ hψ : G(p) →* H(p)` is the induced homomorphism
  (`QuotientGroup.map`). `maximalProPQuotientMap_mk` states that it sends the class of `g` to
  the class of `ψ g`, by definition.
- `continuous_maximalProPQuotientMap`: it is continuous, since the quotient map of `G` is a
  quotient map.
- `maximalProPQuotientContinuousMap p ψ hψ` is the same map as a continuous homomorphism.
- `maximalProPQuotientMk p : G →ₜ* G(p)` is the quotient map as a continuous homomorphism.

## Action on finite sets

Let `G` act continuously on a finite discrete set `S`.

- `isOpen_ker_toPermHom`: the kernel of `G → Perm S` is open. It is the finite intersection over
  `s ∈ S` of the open stabilisers.
- `kerToPermHomOpenNormal` is this kernel as an open normal subgroup.
- `maximalProPKernel_le_ker_toPermHom`: if the image of `G` in `Perm S` is a `p`-group, the
  kernel of the maximal pro-`p` quotient lies in the kernel of the action. Indeed
  `G ⧸ ker` is isomorphic to that image (`QuotientGroup.quotientKerEquivRange`).
- `smul_eq_of_mem_maximalProPKernel`: such an action is trivial on `maximalProPKernel p G`.
  Applied to the fibre of a finite étale cover, this is the statement that the monodromy of a
  cover with `p`-group monodromy factors through `π₁(p)`.
