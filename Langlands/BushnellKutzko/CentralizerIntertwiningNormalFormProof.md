# Normal form of the elements of `B_β^×` intertwining an inflated cuspidal representation of `U(𝔅_β)`: proof

The module `Langlands.BushnellKutzko.CentralizerIntertwiningNormalFormProof` proves

`centralizerIntertwiningNormalForm : CentralizerIntertwiningNormalFormStatement.{uF, uV}`,

where the proposition is defined in the module
`Langlands.BushnellKutzko.CentralizerIntertwiningNormalForm`. The theorem depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Statement

Let `S` be a simple stratum over a nonarchimedean local field `F`, `E = F[β]`
(`elementAlgebra S.b`), `𝓛_E = S.chain.subfieldChain E _` the `𝔬_E`-lattice chain of `𝔅_β`,
of period `e`, `k_E` the residue field of `𝔬_E`, and
`U = U(𝔅_β) = relativeUnitFiltration S.chain S.b 0`. Let `σ₀` be a cuspidal representation
of `GL_f(k_E)`, `b i` bases of the layers `L_i / L_{i+1}`, `0 ≤ i < e`, `φ : U → GL_f(k_E)^e`
a layer reduction, `v i k ∈ L_i` vectors with class `b i k`, and `π` an irreducible element of
`𝔬_E`. Then every `y ∈ B_β^× = centralizerUnitGroup S.b` that intertwines
`(tensorPowerRepresentation σ₀ e).comp φ` has a permutation `τ` of `Fin e`, integers `a i`
and an element `w ∈ B_β^×` with

`w (v i k) = π ^ (a i) • v (τ i) k` for all `i, k`, and `y ∈ U w U`.

## Source

Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73` (PDF page = printed page
+ 12): (5.5.4) and Proposition (5.5.5), printed pp. 182–183, and (5.5.8)–(5.5.9), printed
pp. 183–184. The `v i k` form an `E`-basis of `V` (`RelativeSplitting.exists_basis_of_lifts`);
relative to it, the elements `w` of the statement are those of `W̃(𝔅) = W₀(𝔅) ⋉ D(𝔅)`, with
`τ` giving the block permutation in `W₀(𝔅)` and the `π ^ (a i)` the block scalars in `D(𝔅)`.
The statement is (5.5.11), printed p. 185, at the level of `U(𝔅)`.

## Proof

Scalar restriction `centralizerUnitsRestrictScalars S.b : Aut_E(V) → Aut_F(V)` is injective
with image `B_β^×`, and carries the group `𝓛_E.unitFiltration 0` of `E`-linear units of the
order isomorphically onto `U` (as in `Langlands.BushnellKutzko.RelativeCuspidalLayer`).
Composing `φ` with this isomorphism gives a layer reduction `φ_E` of
`𝓛_E.unitFiltration 0`. Write `y` as the image of an `E`-linear automorphism `y'`. By
`selfIntertwines_comp_mulEquiv_iff`, `y'` intertwines
`(tensorPowerRepresentation σ₀ e).comp φ_E`. Then
`LevelZeroIntertwining.exists_normalForm` gives `τ`, `a`, and `E`-linear automorphisms `m`,
`g`, `g'` with `g, g'` units of the order, `y' = g m g'` and
`m (v i k) = π ^ (a i) • v (τ i) k`. The element `w` is the image of `m`, and `y` is the
product of the images of `g`, `m` and `g'`.
