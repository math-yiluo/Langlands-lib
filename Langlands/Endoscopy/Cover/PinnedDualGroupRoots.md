# Root homomorphisms of the coroots for pinned dual groups

The module `Langlands.Endoscopy.Cover.PinnedDualGroupRoots` proves the converse half of
`PinnedDualGroup.RootsStatement` (module `Langlands.Endoscopy.Cover.PinnedDualGroup`). That
statement says: for a pinned dual group `D : PinnedDualGroup P b L` and a nonzero cocharacter
`y` of `T_K`, there is a homomorphism `u : Multiplicative ℂ →* ComplexGL L.n` with `u ≠ 1` and
`TransferFactor.IsDualRootHom L.group D.torusEmbedding y u` exactly when `y` is a coroot of
`P`. Here `IsDualRootHom` asks that `u` takes values in `L.group` over `1` and satisfies
`j(t) u(c) j(t)⁻¹ = u(t(y) c)` for every `t` in the dual torus, with `j = D.torusEmbedding`.

The module proves that every coroot has such a `u`. The forward implication, that `y` must be a
coroot, is not proved here: `PinnedDualGroup.roots_of_forward` takes it as a hypothesis and
returns `RootsStatement`.

## Construction

For a coroot `P.coroot k`, the matched root of the pinning is
`α = D.datum.indexEquiv.symm k`, because `D.datum` is an equivalence of the root datum of the
pinning with `P.flip`. The Chevalley system of the pinning
(`Langlands.GroupScheme.SplitPinning.exists_chevalleySystem`, applied to the normalized simple
root parametrizations of the pinning) gives a root parametrization `x` of `α`: a closed
immersion `𝔾ₐ → D.group` onto the root subgroup of `α` that is equivariant for the torus with the
character `α`. Its complex points, through the matrix representation `D.matrix`, form the
required `u`.

## Contents

* `PinnedDualGroup.rootParametrizationPoint D x`: the homomorphism `c ↦ x(c)` from
  `Multiplicative ℂ` to the complex points of `D.group`, for a root parametrization `x` of a root
  of the pinning (additivity is `RootParametrization.rationalPoint_add`).
* `PinnedDualGroup.isDualRootHom_rootParametrization D k x`: for a root parametrization `x` of
  `D.datum.indexEquiv.symm k`, the composite `D.matrix ∘ x` is a root homomorphism of
  `P.coroot k`. Its values are matrices of complex points of `D.group`, hence in `L.group` over
  `1` (`PinnedDualGroup.matrix_mem_group`). The equivariance is the torus equivariance of `x` at
  the complex point `D.torusPoint t` of the torus, where the root takes the value `t(P.coroot k)`
  (`PinnedDualGroup.charValue_torusPoint`), pushed through the group homomorphism `D.matrix`. The
  proof is the one of `PinnedDualGroup.isDualRootHom` for the simple roots, with an arbitrary
  root parametrization in place of the normalized simple one.
* `PinnedDualGroup.exists_isDualRootHom_coroot D k`: such a root homomorphism exists and is not
  `1`. The root parametrization comes from `exists_chevalleySystem`. It is nontrivial because
  `x(1) ≠ 1` (`RootParametrization.rationalPoint_ne_one`) and `D.matrix` is injective
  (`PinnedDualGroup.matrix_injective`).
* `PinnedDualGroup.exists_isDualRootHom_of_mem_range_coroot D hy`: the same for any
  `y ∈ Set.range P.coroot`.
* `PinnedDualGroup.roots_of_forward hF`: `RootsStatement` holds if the forward half `hF` holds,
  for all the same data as in `RootsStatement`. `hF` says that a nonzero `y` with a nontrivial
  root homomorphism lies in `Set.range P.coroot`.
