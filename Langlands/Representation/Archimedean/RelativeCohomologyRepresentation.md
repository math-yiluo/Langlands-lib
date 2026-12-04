# A commuting group action on relative Lie algebra cohomology

Let `P` be a Harish-Chandra pair for a group `K` and a complex Lie algebra `L = 𝔤`, let
`(ρ, π)` be actions of `K` and `L` on a complex vector space `V`, and let `(ξK, ξL)` be actions
on a second space `E`. The module
`Langlands.Representation.Archimedean.RelativeCohomologyRepresentation` treats a
representation `σ` of a monoid `G` on `V` whose operators commute with all `ρ k` and all
`π x` (hypotheses `hK` and `hL`).

## The representation

`commutingCoefficientIntertwiner ρ π σ hK hL g` is the operator `σ g` as a coefficient
intertwiner of `(ρ, π)`. Tensoring with the identity of `E`
(`tensorRightCoefficientIntertwiners`) and applying the functoriality `cohomologyMap` of
relative cohomology gives `tensorCohomologyRepresentation P ρ π σ hK hL ξK ξL q`, the
representation of `G` on `H^q(𝔤, K; V ⊗ E)` (`P.tensorCohomology ρ π ξK ξL q`) in which `g`
acts through the coefficient map `σ g ⊗ 1`; `cohomologyMap_id` and `cohomologyMap_comp` give the
identities of a representation. By `tensorCohomologyRepresentation_mk`, `g` sends the class of
a cocycle `z` to the class of `(σ g ⊗ 1) ∘ z`.

`compAlternatingMap_mem_cocycles` from `RelativeCohomologyFiniteVectors` says that composing a cocycle with a coefficient intertwiner
gives a cocycle. `alternatingRTensorRepresentation L E σ q` is the representation of `G` on all
alternating maps `L^q → V ⊗ E` by composition with `σ g ⊗ 1`, and
`tensorCocycleSubrepresentation` is its subrepresentation of relative cocycles.

## Semisimplicity

`isSemisimpleRepresentation_tensorCohomologyRepresentation` proves: if `L` and `E` are
finite-dimensional and `σ` is semisimple, then `tensorCohomologyRepresentation` is semisimple
in every degree. Choose bases `(b_j)` of `L` and `(e_m)` of `E` with dual coordinate
functionals `e_m^*`. For a tuple `t = (t_1, …, t_q)` of basis indices of `L` and a basis index
`m` of `E`, the map `z ↦ (1 ⊗ e_m^*)(z(b_{t_1}, …, b_{t_q}))` from alternating maps to `V` is
linear and equivariant, because `σ g ⊗ 1` commutes with `1 ⊗ e_m^*`. An alternating map on
which all these finitely many maps vanish is zero: it vanishes on all tuples of basis
vectors (`Module.Basis.ext_alternating`), and an element of `V ⊗ E` with vanishing coordinates
is zero (`eq_zero_of_coord_rTensor`). Hence the alternating maps embed equivariantly into a
finite direct sum of copies of `σ` and form a semisimple representation
(`isSemisimpleRepresentation_of_jointly_injective` in
`Langlands.Representation.SemisimpleIntertwining`). The cocycles are a stable subspace, and the
cohomology is the quotient of the cocycles by the coboundaries with equivariant quotient map,
so it is semisimple by `isSemisimpleRepresentation_of_subquotient`.

This is the algebraic step behind the semisimplicity of the cohomology of compact Shimura
varieties drawn from Matsushima's formula (Harris and Taylor, *The Geometry and Cohomology of
Some Simple Shimura Varieties*, §III.2, printed p. 103): the finite-adelic group acts on
`H^q(𝔤, K_∞; 𝒜 ⊗ ξ)` through the automorphic forms `𝒜`.
