# Congruence kernels through an ordered open cell

Module `Langlands.GroupScheme.IntegralModel.OrderedCellCongruence`,
namespace `Langlands.GroupScheme.IntegralModel`.
All declarations are at an arbitrary universe `u`.

## Setting

`R` is a local domain with fraction field `K`, `G` a group scheme over `Spec K` and `M`
an integral model of `G` (`IntegralModel R K G`). For `i : Fin n` there are group schemes
`A i` over `Spec K`, homomorphisms `incl i : A i ⟶ G`, integral models `N i` of `A i` and
homomorphisms of models `φ i : (N i).Hom M (incl i)`. `RelativeRoot.orderedMultiplication`
is the ordered multiplication morphism from the finite product of the `N i` to `M`. For
`k : ℕ+`, `M.congruenceKernelAt k` is the kernel of reduction modulo `𝔪^k` on integral
sections and `M.congruenceSubgroupAt k` its image in `G(K)`.

In Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), the congruence subgroups
of the models of §8.5 (Proposition 8.5.16) are computed through their open cells: a point
congruent to the identity lies in the cell, and its coordinates are congruent to the
identity. The results here are that step for an arbitrary ordered open cell; they are
internal to the Library.

## Statements

- `one_comp_orderedMultiplication`: the ordered product of the identity sections is the
  identity section of `M`. For this statement `R` need not be local; it is still a domain
  with fraction field `K`.
- `exists_congruenceFactors_of_isOpenImmersion`: if the ordered multiplication of the
  `φ i` is an open immersion, then every `g ∈ M.congruenceSubgroupAt k` equals
  `∏ᵢ incl i (zᵢ)` (ordered as in `List.ofFn`) for integral sections `zᵢ` of the `N i`
  with `zᵢ ∈ (N i).congruenceKernelAt k`.
- `orderedProduct_mem_congruenceSubgroupAt`: conversely, for any homomorphisms `φ i`,
  such an ordered product of points of the congruence kernels lies in
  `M.congruenceSubgroupAt k`.

## Implemented proof

The identity of the product maps to the identity of `M` because each `φ i` is a group
homomorphism (`comp_orderedMultiplication`, `map_one`). For
`exists_congruenceFactors_of_isOpenImmersion`, a section `x` of `M` in the `k`-th kernel
is a point of the congruence fibre `sectionFiber R M.group.X k 1`
(`congruenceKernelSectionFiberEquiv`, module `CongruenceCell`). The open immersion is
bijective on pointed congruence fibres (`sectionFiberMap_bijective`, module
`CongruenceChart`), so `x = y ≫ c` for a section `y` of the product congruent to the
identity. Its coordinates `y ≫ π_i` (`finiteProductPointsEquiv`) are congruent to the
identity, hence lie in the congruence kernels, and the generic point of `y ≫ c` is the
ordered product of their generic points (`integralPointMap_orderedPoints`). The converse
is `Hom.map_mem_congruenceSubgroupAt` and closure of a subgroup under list products.
