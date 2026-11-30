# Intertwining spaces of an inflated cuspidal representation of `U(𝔅)` have dimension at most one

The module `Langlands.BushnellKutzko.LevelZeroIntertwiningDimension` (namespace
`Langlands.BushnellKutzko.LevelZeroIntertwining`) proves the theorem
`finrank_intertwiningSpace_le_one`.

## Statement

Let `F` be a nonarchimedean local field, `E/F` a finite field extension acting on the
`F`-vector space `V`, and `𝓛` an `𝔬_F`-lattice chain in `V` normalized by `E^×`. Write
`𝓒 = 𝓛.subfieldChain E hL` for the same lattices as a chain over `𝔬_E`, of period `e`,
`U = 𝓒.unitFiltration 0` for the group of `E`-linear units of its order, and `k_E` for the
residue field of `𝔬_E`. Let `b i` be bases indexed by `Fin f` of the layers `L_i / L_{i+1}`,
`0 ≤ i < e`, and `φ : U → GL_f(k_E)^e` a homomorphism with `IsLayerReduction 𝓒 U _ b φ`. Let
`σ₀` be an irreducible cuspidal representation of `GL_f(k_E)` on a finite-dimensional complex
vector space, and `τ = (tensorPowerRepresentation σ₀ e).comp φ` the inflation to `U` of
`σ₀ ⊗ ⋯ ⊗ σ₀`. Then for every `E`-linear automorphism `y` of `V`

`Module.finrank ℂ (intertwiningSpace τ τ y) ≤ 1`.

Here `intertwiningSpace τ τ y` is the space of linear maps `T` with
`T ∘ τ(y h y⁻¹) = τ(h) ∘ T` for all `h ∈ U ∩ y⁻¹ U y`.

## Source

Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73` (PDF page = printed page
+ 12): Proposition (5.5.5) and its proof, printed pp. 182–183, for the vanishing of
intertwiners by cuspidality, and Lemma (5.6.15), printed p. 193, for the bound by one. The
source works with the group `W̃` of (5.5.4), printed p. 182: the matrices that are monomial
in a fixed basis, with nonzero entries powers of a prime element `π_E`. It satisfies
`B^× = U(𝔅_m) W̃ U(𝔅_m)`. Proposition (5.5.5) shows that an element of `W̃`
that intertwines the inflated cuspidal representation of `U(𝔅)` normalises the
block-diagonal unit group `𝔐(𝔅)^×`. Its proof gets the vanishing of intertwiners at
non-normalising elements from cuspidality. Lemma (5.6.15) treats the subgroup `W̃(𝔅)` of
(5.5.9), printed p. 183, whose elements normalise `𝔐(𝔅)^×`. It bounds the intertwining at
`w ∈ W̃(𝔅)` by Schur's lemma for the irreducible restriction to `𝔐(𝔅)^×`. This bound
supplies surjectivity in the Hecke algebra isomorphism (5.6.6). The proof here uses neither
(5.5.4) nor (5.6.6). It treats every
`E`-linear automorphism `y` directly, through common splitting bases of `𝓛` and its
translates `y⁻¹ 𝓛` and `y 𝓛`, and gets the bound from Schur's lemma on
`U ∩ y⁻¹ U y`.

## Auxiliary results

- `conj_mem_unitFiltration_one`: if `u - 1 ∈ (g 𝓛).endFiltration 1`, then
  `g⁻¹ u g ∈ 𝓒.unitFiltration 1`.
- `conj_mem_unitFiltration_zero`: if `u` and `u⁻¹` lie in `(g 𝓛).endFiltration 0`, then
  `g⁻¹ u g ∈ U`.

Both follow from `mem_endFiltration_translate`.

## Proof

Write `τ̄ = tensorPowerRepresentation σ₀ e`. The residue field `k_E` is finite. By
`LevelZero.sum_tensorPower_cornerU_eq_zero`, cuspidality gives, for `0 < r < f`,
`∑_Z τ̄(Pi.mulSingle i (cornerU r Z)) = 0`, the sum over all `f × f` matrices `Z` over `k_E`.
Conjugating by `Pi.mulSingle i g`, the same holds for the elements `g · cornerU r Z · g⁻¹`.

Apply `RelativeSplitting.dichotomy` to `𝓛` and the chain `y⁻¹ 𝓛`.

1. *First case for `y⁻¹ 𝓛`.* There are `i`, `r`, `g` and, for every `Z`, an element
   `u_Z ∈ U` with `u_Z - 1 ∈ (y⁻¹ 𝓛).endFiltration 1` and
   `φ(u_Z) = Pi.mulSingle i (g · cornerU r Z · g⁻¹)`. Then `y u_Z y⁻¹ ∈ 𝓒.unitFiltration 1`,
   so `u_Z ∈ U ∩ y⁻¹ U y` and `τ(y u_Z y⁻¹) = 1` (`layerReduction_eq_one`). The intertwining
   relation gives `T = τ(u_Z) ∘ T`. Summing over `Z`, `|M_f(k_E)| · T = 0`, so `T = 0` and
   the intertwining space is zero.
2. *Second case for `y⁻¹ 𝓛`.* Apply the dichotomy to `𝓛` and `y 𝓛`.
   - *First case for `y 𝓛`.* With `u_Z` as before for the chain `y 𝓛`, put
     `h_Z = y⁻¹ u_Z y ∈ 𝓒.unitFiltration 1`. Then `h_Z ∈ U ∩ y⁻¹ U y`, `τ(h_Z) = 1` and
     `y h_Z y⁻¹ = u_Z`, so `T ∘ τ(u_Z) = T`. Summing over `Z` gives `T = 0` again.
   - *Second case for both.* There are adapted bases with constant indices on blocks for
     `y⁻¹ 𝓛` and for `y 𝓛`. By `RelativeSplitting.exists_layerReduction_eq` for `y⁻¹ 𝓛`,
     every `m ∈ GL_f(k_E)^e` is `φ(u)` with `u ∈ U ∩ y⁻¹ U y`; so `τ` restricted to
     `D = U ∩ y⁻¹ U y` is `τ̄` composed with a surjection, hence irreducible
     (`isIrreducible_tensorPower`, `Induction.isIrreducible_comp_of_surjective`). By the same
     theorem for `y 𝓛`, every `m` is `φ(u)` with `h = y⁻¹ u y ∈ D` and `y h y⁻¹ = u`; so
     `h ↦ τ(y h y⁻¹)` is irreducible on `D`. The intertwining space is the space of
     intertwining maps between these two irreducible representations of `D`, of dimension at
     most one by `finrank_intertwiningMap_le_one`.
