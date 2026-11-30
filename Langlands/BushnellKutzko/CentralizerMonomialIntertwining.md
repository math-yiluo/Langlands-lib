# Monomial elements of `B_β^×` intertwine the inflated tensor power on `U(𝔅_β)`

The module `Langlands.BushnellKutzko.CentralizerMonomialIntertwining` proves the theorem
`centralizerMonomial_mem_selfIntertwining`, the converse of the normal form
`CentralizerIntertwiningNormalFormStatement`.

## Statement

Let `S` be a simple stratum over a nonarchimedean local field `F`, `E = F[β]`
(`elementAlgebra S.b`), `𝓛_E = S.chain.subfieldChain E _` the `𝔬_E`-lattice chain of `𝔅_β`,
of period `e`, `k_E` the residue field of `𝔬_E`, and
`U = U(𝔅_β) = relativeUnitFiltration S.chain S.b 0`. Let `σ₀` be a representation of
`GL_f(k_E)` on a nonzero complex vector space, `b i` bases of the layers `L_i / L_{i+1}`,
`0 ≤ i < e`, `φ : U → GL_f(k_E)^e` a layer reduction, `v i k ∈ L_i` vectors with class
`b i k`, and `π` an irreducible element of `𝔬_E`. Let `τ` be a permutation of `Fin e`, `a i`
integers, and `w ∈ B_β^× = centralizerUnitGroup S.b` with

`w (v i k) = π ^ (a i) • v (τ i) k` for all `i, k`.

Then `w ∈ representationSelfIntertwining ((tensorPowerRepresentation σ₀ e).comp φ)`.

## Source

Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73` (PDF page = printed page
+ 12): the groups `W₀(𝔅)`, `D(𝔅)` of (5.5.8)–(5.5.9), printed pp. 183–184, and (5.5.11),
printed p. 185. The `v i k` form an `E`-basis of `V`
(`RelativeSplitting.exists_basis_of_lifts`); relative to it, the elements `w` of the statement
are those of `W̃(𝔅) = W₀(𝔅) ⋉ D(𝔅)`, with `τ` giving the block permutation in `W₀(𝔅)` and the
`π ^ (a i)` the block scalars in `D(𝔅)`.

## Proof

Scalar restriction `centralizerUnitsRestrictScalars S.b : Aut_E(V) → Aut_F(V)` is injective
with image `B_β^×` and carries `𝓛_E.unitFiltration 0` isomorphically onto `U` (as in
`Langlands.BushnellKutzko.RelativeCuspidalLayer`). Write `w` as the image of an `E`-linear
automorphism `m`; it satisfies the same formula on the `v i k`. By
`LevelZeroIntertwining.intertwines_of_monomial`, `m` intertwines the inflation along the
layer reduction of `𝓛_E.unitFiltration 0` obtained from `φ`, and
`selfIntertwines_comp_mulEquiv_iff` transports this to `w`.
