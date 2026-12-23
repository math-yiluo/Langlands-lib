# Equivariant additive maps are scalings of root parametrizations

Let `G` be a group scheme over a commutative ring `R`, let `i` be a split torus in `G` with
character lattice `ℤ^I`, and let `v : 𝔾ₐ ⟶ G` be a parametrization of the root subgroup of a
nonzero weight `m` (`IsRootParametrization i m v`).

`IsRootParametrization.exists_scalar_of_equivariant` shows that every homomorphism
`x : 𝔾ₐ ⟶ G` which is equivariant for the torus with weight `m`, that is
`t · x(c) · t⁻¹ = x(m(t) c)` on all points, has the form `x = (c ↦ r c) ≫ v` for one
`r : R` (a composition with `scaleHom r`). The lemma combines two facts already in the
Library: the root subgroup represented by `v` contains every `T`-stable additive image on
which `T` acts through `m`, and the endomorphisms of `𝔾ₐ` that are equivariant for a nonzero
weight are scalings.

## Proof

1. The image of `x` lies in the relative root subgroup of `m`, by
   `LocalRootGroup.rootPoint_mem_subgroup` applied to the equivariance hypothesis.
2. Since `v` represents that subgroup, `x` factors as `q ≫ v` with `q : 𝔾ₐ ⟶ 𝔾ₐ`
   (`liftOfLE`).
3. Cancelling the monomorphism `v`, the map `q` is equivariant for the weight `m` acting on
   both sides. The self-pairing `∑ m_k²` is a positive integer since `m ≠ 0`, so
   `exists_scaleHom_of_weight` shows that `q` is a scaling by some `r : R`.
