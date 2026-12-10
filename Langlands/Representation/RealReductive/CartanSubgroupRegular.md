# Regular elements of a Cartan subgroup

Module: `Langlands.Representation.RealReductive.CartanSubgroupRegular`.

Let `G` have connected real points, `𝔥` a θ-stable Cartan subalgebra (`IsThetaStableCartan`)
whose root spaces `cartanRootSpace 𝔥 α ⊆ 𝔤_ℂ` are one-dimensional, `P` a positive system of its
roots, and `h` an element of the Cartan subgroup `B = R.cartanSubgroup 𝔥` with `ξ_α(h) ≠ 1` for
every `α ∈ P` (`ξ_α = cartanRootCharacter 𝔥 α`). Then `h` is regular. Regularity
(`IsRegular`) is the nonvanishing of the Weyl discriminant, the coefficient `d_ℓ(h)` of `t^ℓ`,
`ℓ = rank 𝔤_ℂ`, in `det(t − (Ad h − 1))` (Wallach 1988, §2.4.4, printed p. 63). The criterion is
deduced in this module from that definition, as described under Proof.

## Main results

- `isRegular_of_cartanRootCharacter_ne_one`: the statement above.
- `isRegular_of_mem_rhoCoverRegularSet`: every point `(h, z)` of the regular set
  `R.rhoCoverRegularSet 𝔥 P` of the ρ-cover has `h` regular.
- `maxGenEigenspace_adjoint_eq_of_forall_ne`: if `𝔥` is a Cartan subalgebra and `Ad(h)` fixes no
  nonzero vector of any root space, the generalized `1`-eigenspace of `Ad(h)` on `𝔤` is `𝔥`.
- `complexAdjoint_ne_self_of_mem_cartanRootSpace`: with one-dimensional root spaces, a `†`-stable
  `𝔥` and `ξ_α(h) ≠ 1` for every `α ∈ P`, `Ad(h)` fixes no nonzero vector of any root space. On a
  one-dimensional root space a fixed nonzero vector forces `ξ_α(h) = 1`
  (`cartanRootCharacter_eq_one_of_fixed`), and then `ξ_{±α}(h) = 1` for the member `±α` of `P`.
- `exists_pow_ad_tmul_eq_zero_of_mem_maxGenEigenspace`: under the conclusion of the previous item,
  every `ad(1 ⊗ Y)`, `Y ∈ 𝔥`, is nilpotent on the generalized `1`-eigenspace of the complexified
  `Ad(h)`.
- Auxiliary facts: the operators `ad(1 ⊗ Y)`, `Y ∈ 𝔥`, commute with each other
  (`commute_ad_tmul`, as `𝔥` is abelian) and with the complexified `Ad(h)`
  (`commute_complexAdjoint_ad_tmul`); `ad(1 ⊗ Y)^k (1 ⊗ X) = 1 ⊗ ad(Y)^k X`
  (`ad_tmul_pow_apply_tmul`); `X ↦ 1 ⊗ X` is injective (`eq_zero_of_one_tmul_eq_zero`) and maps
  the generalized `1`-eigenspace of `Ad(g)` into that of the complexified `Ad(g)`
  (`one_tmul_mem_maxGenEigenspace_complexAdjoint`).

## Proof

The generalized `1`-eigenspace `N` of the complexified `Ad(h)` on `𝔤_ℂ` is stable under the
commuting operators `ad(1 ⊗ Y)`, `Y ∈ 𝔥`, and decomposes into their simultaneous generalized
eigenspaces. A nonzero summand for a nonzero weight `χ` would contain a common kernel vector of
the commuting nilpotent operators `Ad(h) − 1` and `ad(1 ⊗ Y) − χ(Y)`, that is a nonzero vector of
the root space of the root `χ` fixed by `Ad(h)`, which is excluded. So `N` has only the zero
generalized weight: every `ad(1 ⊗ Y)` is nilpotent on `N`
(`exists_pow_ad_tmul_eq_zero_of_mem_maxGenEigenspace`).

The descent to `𝔤` goes along `X ↦ 1 ⊗ X`. If `X` lies in the real generalized `1`-eigenspace of
`Ad(h)`, then `1 ⊗ X ∈ N` (`one_tmul_mem_maxGenEigenspace_complexAdjoint`), and
`ad(1 ⊗ Y)^k (1 ⊗ X) = 1 ⊗ ad(Y)^k X` (`ad_tmul_pow_apply_tmul`). Since `X ↦ 1 ⊗ X` is injective
(`eq_zero_of_one_tmul_eq_zero`), some power of every `ad(Y)` kills `X`. So the real generalized
`1`-eigenspace lies in the generalized zero weight space of `𝔥` in `𝔤`, which is `𝔥` for a Cartan
subalgebra. Since `h ∈ B` centralizes `𝔥`, `Ad(h)` fixes `𝔥`, so the real generalized
`1`-eigenspace is exactly `𝔥` (`maxGenEigenspace_adjoint_eq_of_forall_ne`).

The dimension of the generalized `1`-eigenspace of `Ad(h)`, which is the generalized
`0`-eigenspace of `Ad(h) − 1` (`adjointDifference`), is the trailing degree of the characteristic
polynomial of `Ad(h) − 1`. This degree is therefore `dim 𝔥`, the rank of `𝔤`
(`finrank_cartan_eq_rank`). For `G` with connected real points the Weyl discriminant is the
coefficient of degree `rank 𝔤` of that polynomial
(`weylDiscriminant_eq_coeff_charpoly_adjointDifference_rank`). Here it is the trailing
coefficient of a monic polynomial, hence nonzero, which is the definition of `R.IsRegular h`.
