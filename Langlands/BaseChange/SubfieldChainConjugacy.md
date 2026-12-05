# Conjugacy of lattice chains normalized by a field

`Langlands.BaseChange.SubfieldChainConjugacy` proves
`subfieldChainConjugacy : SubfieldChainConjugacyStatement`, together with the lemmas it collects.

## Setting

`F` is a non-archimedean local field, `E` a field with `[E : F]` finite, and `V` an `E`-vector
space whose `F`-structure is the restriction of scalars (`IsScalarTower F E V`). A
`LatticeChain 𝒪[F] F V` is a periodic decreasing chain `(L_t)_{t ∈ ℤ}` of `𝒪_F`-lattices in `V`
(Bushnell–Kutzko's lattice chains, as defined in the Library). The chain is *normalized by
`E^×`* if every `a ∈ E^×` lies in its stabilizer `L.stabilizer`, that is, maps each `L_t` onto
some `L_{t + s(a)}`. The Library then provides:

- `L.subfieldChain E hL`: the same lattices, which are `𝒪_E`-modules, regarded as an
  `𝒪_E`-lattice chain; its `period` is the *period over `𝒪_E`*, and its layers
  `Layer t = L_t / L_{t+1}` are vector spaces over the residue field `k_E` of `E`;
- `StratumEquivalence.shift L hL a`, the shift `s(a)` of `a ∈ E^×`;
- `L.mapUnit P`, the image chain `(P L_t)_t` of `L` under `P ∈ Aut_F(V)`;
- `L.unitFiltration 0`, the unit group `U(𝔄)` of the hereditary order of `L`, whose elements are
  the `P ∈ Aut_F(V)` with `P L_t = L_t` for all `t`.

For a block shape `B` of `m + 1` and a uniformizer `ϖ` of `F`, `compositionChain hϖ B` (module
`Langlands.BaseChange.CompositionParahoric`) is the composition lattice chain of `B` in `F^{m+1}`,
whose unit group is `J0 F (blkOf B)`, the parahoric subgroup of `GL_{m+1}(F)` attached to `B`.

## Statement

`SubfieldChainConjugacyStatement` (universes of `F`, `E`, `V`) is the conjunction of:

1. if `L` and `L'` are lattice chains in `V` normalized by `E^×`, with the same period over
   `𝒪_E` and with `|L_t / L_{t+1}| = |L'_t / L'_{t+1}|` for every `t`, then there is an `E`-linear
   automorphism `g` of `V` with `v ∈ L_t ↔ g v ∈ L'_t` for all `t` and `v`, that is,
   `g L_t = L'_t` (`exists_linearEquiv_of_natCard_layer`);
2. if `L` and its image `P L` under some `P ∈ Aut_F(V)` are both normalized by `E^×`, then
   `P = g u` with `g` an `E`-linear automorphism of `V` (viewed in `Aut_F(V)`) and
   `u ∈ U(𝔄) = L.unitFiltration 0` (`exists_linearEquiv_mul_mem_unitFiltration_zero`);
3. if `E` acts `F`-linearly on `F^{m+1}` so that `E^×` normalizes the composition chain of `B`
   and also its image under `g ∈ GL_{m+1}(F)`, then `g = g' u` (as automorphisms of `F^{m+1}`)
   with `g'` an `E`-linear automorphism of `F^{m+1}` and `u ∈ J0 F (blkOf B)`
   (`exists_linearEquiv_mul_mem_J0`).

The module also proves `subfieldChain_period_mul_ramification` (the period over `𝒪_E` times the
ramification index `e(E/F)` is the period over `𝒪_F`), `shift_eq_of_period_eq` (chains with the
same period over `𝒪_E` give every nonzero `a ∈ E` the same shift), `natCard_layer`,
`natCard_layer_eq_of_addEquiv` and `exists_linearEquiv_mapUnit` (part 2 with the conclusion
`g L_t = P L_t`).

## Proof

Periods and shifts. Let `ϖ_E` be a uniformizer of `𝒪_E`. Its shift is the period of the
`𝒪_E`-chain (the Library's `shift_uniformizer`), and the Library's
`fieldShift_uniformizer_mul_ramification` multiplies this shift by `e(E/F)` to get the period of
`L`. The proof casts `LatticeChain.subfieldChain_period_mul_ramification` from natural numbers to integers. Every nonzero `a ∈ E` is `u ϖ_E^k` with `u`
a unit of `𝒪_E` (`exists_factorization`); units have shift `0` (`fieldShift_integerUnit`) and the
shift is additive (`shift_mul`, `shift_zpow`), so `s(a) = k` times the period over `𝒪_E`. Hence
two chains with the same period over `𝒪_E` give `a` the same shift (`shift_eq_of_period_eq`).

Layers. The Library's `exists_normalized_basis` gives an `E`-basis `w` of `V` that splits `L` (a
lattice `L_t` contains `∑ c_j w_j` only if it contains every term `c_j w_j`) and whose indices
`ν_L(w_j)` (the largest `t` with `w_j ∈ L_t`) lie in `[0, e_E)`, `e_E` being the period over
`𝒪_E`. For `0 ≤ t < e_E`, the classes of the `w_j` with `ν_L(w_j) = t` form a `k_E`-basis of
`L_t / L_{t+1}` (the Library's `layerBasis`), so `|L_t / L_{t+1}| = |k_E|^{c_t}` with `c_t` the
number of such `j` (`natCard_layer`).

Conjugacy (part 1). Take such bases `w` for `L` and `w'` for `L'`, with the same index type
`Fin n` up to a reindexing. Since `|k_E| ≥ 2`, equal layer cardinalities give `c_t = c'_t` for
`0 ≤ t < e_E`, and both counts vanish outside `[0, e_E)`. A bijection `σ` of the indices
preserving `ν` on each fibre (`Equiv.ofFiberEquiv`) therefore exists, with
`ν_{L'}(w'_{σ j}) = ν_L(w_j)`. Let `g` be the `E`-linear automorphism with `g w_j = w'_{σ j}`; it
preserves coordinates: the coordinate of `g v` at `w'_{σ j}` is the coordinate `c_j` of `v` at
`w_j`. For a splitting basis, `v ∈ L_t` exactly when `c_j w_j ∈ L_t` for every `j`
(`mem_lattice_iff`), and for `c_j ≠ 0` this holds exactly when `t ≤ ν_L(w_j) + s_L(c_j)`
(`smul_mem_iff`). The same holds for `g v`, `L'` and the reindexed basis, with
`ν_{L'}(w'_{σ j}) = ν_L(w_j)` and `s_{L'}(c_j) = s_L(c_j)`; so `v ∈ L_t ↔ g v ∈ L'_t`.

Images (part 2). The chains `L` and `P L` have the same period over `𝒪_F` (`period_mapUnit`),
hence the same period over `𝒪_E` after dividing by `e(E/F) > 0`. The `F`-linear bijection `P`
maps `L_t` onto `P L_t` and `L_{t+1}` onto `P L_{t+1}`, so it induces a bijection of the layers
and their cardinalities agree (`natCard_layer_eq_of_addEquiv`). Part 1 then gives an `E`-linear
`g` with `g L_t = P L_t` for all `t` (`exists_linearEquiv_mapUnit`). Hence `P^{-1} g` maps each
`L_t` into `L_t`, as does its inverse, so `P^{-1} g ∈ U(𝔄)` (via
`mem_unitFiltration_zero` and `mem_order_iff_mem_endFiltration`), and
`P = g (P^{-1} g)^{-1}` with `u = (P^{-1} g)^{-1} ∈ U(𝔄)`.

Matrices (part 3). Apply part 2 to the composition chain of `B` and `P` the automorphism of
`F^{m+1}` given by `g` (`Matrix.GeneralLinearGroup.toLin g`). The factor `u ∈ U(𝔄)` is the
automorphism of the matrix `Matrix.GeneralLinearGroup.toLin.symm u ∈ GL_{m+1}(F)`, and that matrix
lies in `J0 F (blkOf B)` by `toLin_mem_unitFiltration_zero_compositionChain_iff` of
`CompositionParahoric`.

## Relation to the source

Waldspurger (VI 1) fixes a finite extension `F'/F` of ramification index `e`, residue degree `f`
and degree dividing `n`, puts `n' = n / ef` and `G' = GL(n', F')`, and fixes an `F`-linear
isomorphism `ψ : F'^{n'} → F^n` compatible with the lattice chains (`ψ(L_{i,G'}) = L_{if,G}`),
which gives the embedding `i_ψ : G' → G`. His lemma VI 3 assumes that `ψ` is compatible with
the lattice chains and that `p ∤ e`, where `p` is the residue characteristic of `F`. It takes
`δ ∈ F'^×` that is `F'/F`-cuspidal (VI 2), `γ'` in the first congruence subgroup `I^1_{G'}` of the
Iwahori subgroup of `G'`, `α ∈ P(n/e)` and `g ∈ G`; it puts `γ = δ γ'` and `d = v_{F'}(δ)`, and
supposes that `g^{-1} i_ψ(γ) g` lies in `ζ^{nd/e} I_{α^e}`. Writing `β = α^e` with `t` blocks, its
proof uses these hypotheses to show that `g L^β_{i,G}` is stable under `𝒪_{F'}` (step (1)) and
that `ϖ_{F'} g L^β_{i,G} = g L^β_{i + t/e, G}` (step (4)), so that `F'^×` normalizes the chain
`g L^β`. From (1) and (4) it obtains `g' ∈ G'` and `α' ∈ P(n')` with
`g L^β_{i,G} = g' L^{α'}_{i,G'}` for all `i` (step (5)), deduces `α = f α'` by comparing layer
dimensions, uses the compatibility of `ψ` to get `L^β_{i,G} = L^{α'}_{i,G'}`, and concludes that
`g'^{-1} g L^β_{i,G} = L^β_{i,G}` for every `i`. So `g'^{-1} g` lies in `I_{α^e}`, the subgroup
of `G` fixing each lattice `L^β_i` (I 7); this is the unit group `U(𝔄)` of the setting, not the
stabilizer `L.stabilizer`, which also contains elements shifting the chain, such as `ϖ` times the
identity. Hence `g ∈ i_ψ(G') I_{α^e}`.

Part 3 is the passage from steps (1) and (4) to this conclusion, with `E = F'` acting on `F^n`
through `ψ`: then `i_ψ(G')` is the group of `E`-linear automorphisms of `F^n`, the hypothesis
`hg` is what steps (1) and (4) establish, and the hypothesis `hB` that `E^×` normalizes the
composition chain of `B = α^e` replaces the source's use of `α = f α'` and the compatibility of
`ψ` (which together give `L^β_{i,G} = L^{α'}_{i,G'}`, a chain normalized by `F'^×`). Instead of
comparing `g L^β` with a standard chain `L^{α'}_{G'}` of `G'` as in step (5), part 1 compares
`g L^β` with `L^β` directly through their periods over `𝒪_E` and the cardinalities of their
layers. The module does not prove steps (1) and (4), the divisibility `α = f α'`, or the
existence of a compatible `ψ`.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), VI 1 (the compatible isomorphism `ψ` and `i_ψ`,
printed p. 883) and VI 3 (the lemma and its proof, steps (1)–(5) and the conclusion
`g ∈ i_ψ(G') I_{α^e}`, printed pp. 883–885).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
