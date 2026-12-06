# Composition chains normalized by a field

`Langlands.BaseChange.SubfieldStandardChain` proves
`subfieldStandardChain : SubfieldStandardChainStatement`, together with the lemmas it collects.

## Setting

`F` is a non-archimedean local field, `q = |𝓀[F]|` the order of its residue field, `E` a field
with `[E : F]` finite, ramification index `e = subfieldRamificationIndex F E` and residue degree
`f = subfieldResidueDegree F E`, and `V` an `E`-vector space whose `F`-structure is the
restriction of scalars (`IsScalarTower F E V`). A `LatticeChain 𝒪[F] F V` is a periodic
decreasing chain `(L_t)_{t ∈ ℤ}` of `𝒪_F`-lattices in `V` (Bushnell–Kutzko's lattice chains, as
defined in the Library), with layers `Layer t = L_t / L_{t+1}`. The chain is *normalized by
`E^×`* if every `a ∈ E^×` lies in its stabilizer `L.stabilizer`, that is, maps each `L_t` onto
some `L_{t + s(a)}`. For such a chain, `L.subfieldChain E hL` is the same family of lattices,
which are `𝒪_E`-modules, regarded as an `𝒪_E`-lattice chain; its layers are vector spaces over
the residue field `k_E` of `E`. `L.mapUnit P` is the image chain `(P L_t)_t` of `L` under
`P ∈ Aut_F(V)`.

For a block shape `B : BlockShape (m + 1)`, that is, an ordered composition
`(B.size 0, …, B.size (t − 1))` of `m + 1` into `t = B.length` blocks (indexed from `0`), and a
uniformizer `ϖ` of `F`, `compositionChain hϖ B` (module
`Langlands.BaseChange.CompositionParahoric`) is the composition lattice chain of `B` in
`F^{m+1}`. It has period `t` (`period_compositionChain`); for `0 ≤ i ≤ t` its lattice of index
`i` consists of the vectors with integral coordinates whose coordinates in the last `i` blocks
lie in the maximal ideal of `𝒪[F]`. For `i : Fin t`, `i.rev = t − 1 − i`.

## Statement

`SubfieldCompleteChainCoordinatesStatement` starts with a specified
\(E^\times\)-normalized chain \(M\) on \(F^{m+1}\) of period
\(e\dim_E F^{m+1}\). If \(B\) has that many blocks, each of size \(f\),
there is an \(F\)-linear automorphism taking \(M_i\) to the \(i\)-th lattice
of `compositionChain hϖ B` for every integer \(i\). In particular it takes
the specified zeroth lattice \(M_0\) to the standard integral lattice.

`SubfieldStandardChainStatement` (universes of `F`, `E`, `V`) is the conjunction of:

1. if `L` is a lattice chain in `V` normalized by `E^×`, then for every `t ∈ ℤ` there is `c ∈ ℕ`
   with `|L_t / L_{t+1}| = q^{f c}` (`exists_natCard_layer_eq_pow`);
2. if `V` is finite-dimensional and nonzero, there is a lattice chain `M` in `V` normalized by
   `E^×`, of period `e · dim_E V`, all of whose layers have `q^f` elements
   (`exists_complete_chain`);
3. for a block shape `B` of `m + 1` with `t` blocks and `i : Fin t`, the layer of index `i` of
   `compositionChain hϖ B` has `q^{B.size (t − 1 − i)}` elements
   (`natCard_layer_compositionChain`);
4. if `E` acts `F`-linearly on `F^{m+1}` (`Module E (Fin (m + 1) → F)` with
   `IsScalarTower F E (Fin (m + 1) → F)`) and `E^×` normalizes the image of
   `compositionChain hϖ B` under some `P ∈ Aut_F(F^{m+1})`, then `f` divides `B.size j` for every
   block `j` (`subfieldResidueDegree_dvd_size`);
5. in the same setting, if `B` has `e · dim_E F^{m+1}` blocks, all of size `f`, then `E^×`
   normalizes the image of `compositionChain hϖ B` under some `P ∈ Aut_F(F^{m+1})`
   (`exists_mapUnit_compositionChain_normalized`).

The module also proves `natCard_layer_eq_pow_finrank` (the exponent in part 1 is `f` times the
dimension over `k_E` of the layer of `L.subfieldChain E hL`) and the following facts about an
arbitrary lattice chain `L` over `𝒪_F`: `natCard_layer_eq_of_addEquiv` (an additive bijection
`h` of `V` with `v ∈ L_s ↔ h v ∈ L'_{s+d}` for all `s` gives `|L_t/L_{t+1}| =
|L'_{t+d}/L'_{t+d+1}|`, stated for `LatticeChain O K V` in general), `natCard_interval_eq_prod`
(`|L_0 / L_k| = ∏_{0 ≤ t < k} |L_t / L_{t+1}|`), `natCard_layer_mapUnit` (images under
`Aut_F(V)` have layers of the same cardinalities), `natCard_layer_add_mul_period` (layer
cardinalities are periodic), `natCard_layer_eq_of_forall_lt` (layers with index in `[0, period)`
of a common cardinality force all layers to have it) and `scalarUnits_mem_stabilizer` (`F^×`
normalizes every chain).

## Proof

Layer bookkeeping. An additive bijection `h` with `v ∈ L_s ↔ h v ∈ L'_{s+d}` restricts to
bijections `L_t → L'_{t+d}` that respect the relations modulo `L_{t+1}` and `L'_{t+d+1}`, so
it induces a bijection of the layers (`natCard_layer_eq_of_addEquiv`). Applied to `P` and the
image chain this gives `natCard_layer_mapUnit`; applied to multiplication by `ϖ^k`, which maps
`L_s` onto `L_{s + k · period}` by the Library's `smul_mem_iff` and `ordOf_zpow`, it gives
`natCard_layer_add_mul_period`, and `natCard_layer_eq_of_forall_lt` follows by writing
`t = (t mod period) + (t div period) · period`. The product formula `natCard_interval_eq_prod`
is induction on `k` with the Library's `natCard_interval_eq_relIndex` and the multiplicativity of
relative indices `relIndex_mul_relIndex_lattice`. For `a ∈ F^×` with `ord(a) = k`, `a L_i =
L_{i + k · period}` again by `smul_mem_iff`, so `a` is in the stabilizer
(`scalarUnits_mem_stabilizer`).

Part 1. The chain `L.subfieldChain E hL` has the same lattices, hence the same layers as
additive groups (`natCard_subfieldChain_layer`). Its layers are finite-dimensional `k_E`-vector
spaces (the lattices of a chain over `𝒪_E` are finitely generated `𝒪_E`-modules), and `k_E` is finite
(`finite_subfieldResidueField`) with `[k_E : 𝓀[F]] = f` (`subfieldResidueDegree_eq_finrank`),
so `|k_E| = q^f` and a layer of `k_E`-dimension `c` has `q^{f c}` elements
(`Module.natCard_eq_pow_finrank`); this is `natCard_layer_eq_pow_finrank`.

Part 2. Choose an `E`-basis `b` of `V` and a uniformizer `ϖ_E` of `𝒪_E`. The Library's
`subfieldBasisChain b hϖ_E` is the chain `(ϖ_E^i · span_{𝒪_E} b)_i`, normalized by `E^×`
(`subfieldBasisChain_normalized`), and `subfieldCompleteRefinement` refines it to a chain `M`
normalized by `E^×` of period `e · dim_E V`. By part 1 each layer of `M` has `q^{f c_t}` elements
with `c_t ≥ 1`, since layers are nonzero (`layer_nontrivial`). Over one period the product of the
layer cardinalities is `|M_0 / M_{period}| = q^{dim_F V}` (`natCard_interval_period`), and
`dim_F V = [E : F] · dim_E V = e f · dim_E V` (`Module.finrank_mul_finrank`,
`subfieldRamificationIndex_mul_residueDegree`). Since `q ≥ 2`, the exponents give
`∑_{0 ≤ t < period} f c_t = f · period`, and with `c_t ≥ 1` every `c_t` equals `1`
(`Finset.sum_eq_sum_iff_of_le`). So the layers of index in `[0, period)` have `q^f` elements, and
then all layers do.

Part 3. The composition chain is the Library's `LatticeChain.blockChain` with jump function
`compositionJump B k = t − 1 − blockIndex B k`. The bijection `jumpEquiv B` from the pairs
`(i, a)` with `i : Fin t` and `a : Fin (B.size i.rev)` to the coordinates `Fin (m + 1)` (the
Library's `B.indexEquiv` after reversing the block index) sends `(i, a)` to a coordinate with
jump `i` (`compositionJump_jumpEquiv`). Transporting the description of the lattices of index
`s ≤ t` (`LatticeChain.mem_blockChain_firstPeriod`) along this bijection puts the chain in the
form required by the Library's `LatticeChain.blockLayerEquiv`, which identifies the layer of
index `i` with `𝓀[F]^{B.size i.rev}` linearly over `𝓀[F]`.

Part 4. Apply part 1 to the image chain at index `j.rev`: its layer there has `q^{f c}` elements
for some `c`. By `natCard_layer_mapUnit` and part 3 it also has `q^{B.size j}` elements
(`j.rev.rev = j`). Since `q ≥ 2`, `B.size j = f c`.

Part 5. Let `L = compositionChain hϖ B`, of period `t = e · dim_E F^{m+1}`, and let `M` be the
chain of part 2. By part 3 and `natCard_layer_eq_of_forall_lt`, every layer of `L` has
`q^{B.size} = q^f` elements, as does every layer of `M`. Both chains are normalized by `F^×`
(`scalarUnits_mem_stabilizer`), and their chains over `𝒪_F` (`subfieldChain F`) have equal
periods by `subfieldChain_period_mul_ramification` of `SubfieldChainConjugacy`. Then
`exists_linearEquiv_of_natCard_layer` of `SubfieldChainConjugacy`, applied with the field `F` in
place of `E`, gives an `F`-linear automorphism `g` with `g M_i = L_i` for all `i`. With
`P = g^{-1}` the image chain `P L` is `M`, which `E^×` normalizes (`mem_stabilizer_congr`).

The same calculation gives `natCard_layer_eq_pow_residueDegree_of_period`
for every normalized chain of period \(e\dim_E V\). The calculation uses
the period and all the nonzero layer dimensions of the supplied chain.
`exists_linearEquiv_compositionChain_of_period` uses those cardinalities
in the chain comparison of Part 5 to match a supplied chain to the
standard chain with the same indices.

## Relation to the source

Waldspurger (VI 1) fixes a finite extension `F'/F` of ramification index `e`, residue degree `f`
and degree dividing `n`, puts `n' = n / ef` and `G' = GL(n', F')`, and calls an `F`-linear
isomorphism `ψ : F'^{n'} → F^n` compatible with the lattice chains if `ψ(L_{i,G'}) = L_{if,G}`
for all `i`, where `(L_{i,G})_i` is the lattice chain of the standard Iwahori subgroup (I 7). He
states that such `ψ` exist. The lattices `L_{if,G}` (`i ∈ ℤ`) form the composition chain of the
shape `(f, …, f)` with `n / f = e n'` blocks. Part 5, with `E = F'` acting on `F^n` (any
`F'`-structure), gives this existence in the following form: some `GL_n(F)`-image `P L` of that
chain is normalized by `F'^×`, so that after transporting the `F'`-structure by `P^{-1}` the chain
`(L_{if,G})_i` itself is normalized by `F'^×`. Part 2 provides a chain with the properties of
`ψ(L_{·,G'})`: an `F'^×`-normalized chain of period `e n'` whose layers have `q^f` elements,
that is, are one-dimensional over the residue field of `F'`. The module does not define the standard chain of
`G'` or construct `ψ`.

In the proof of his lemma VI 3, Waldspurger obtains, from steps (1) and (4), that `F'^×`
normalizes the chain `g L^β_{·,G}` with `β = α^e`, writes it as `g' L^{α'}_{·,G'}` (step (5)),
and compares layer dimensions using `dim_{k_F} k_{F'} = f` to get `α_i = f α'_i` and
`α = f α'`. Part 4 is this divisibility, derived directly from the layers: every layer of an
`F'^×`-normalized chain has `q^{f c}` elements (part 1), while the layers of the composition chain
of `β` have `q^{β_j}` elements (part 3). Applied to `β = α^e`, whose block sizes are those of
`α`, it gives `f ∣ α_i` for every `i`. The module does not prove steps (1) and (4) of the
source; part 4 takes their conclusion as its hypothesis.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), VI 1 (lattice-chain compatible isomorphisms `ψ` and
their existence, printed p. 883) and VI 3 (proof of the lemma, the equality `α = f α'` from
`dim_{k_F} k_{F'} = f`, printed pp. 883–885).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
