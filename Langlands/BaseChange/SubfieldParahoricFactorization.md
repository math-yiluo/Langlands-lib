# Coarsened composition chains and the parahoric factorization of Waldspurger VI 3

`Langlands.BaseChange.SubfieldParahoricFactorization` proves
`subfieldParahoricFactorization : SubfieldParahoricFactorizationStatement`, together with the
lemmas it collects.

## Setting

`F` is a non-archimedean local field with uniformizer `ϖ` (`hϖ : Irreducible ϖ`), `n = m + 1`,
and `ord` is the `ϖ`-adic order (`ordOf hϖ`). `E` is a field with `[E : F]` finite, ramification
index `e = subfieldRamificationIndex F E` and residue degree `f = subfieldResidueDegree F E`.
When `E` acts `F`-linearly on `F^n` (`Module E (Fin (m + 1) → F)` with
`IsScalarTower F E (Fin (m + 1) → F)`), `subfieldUnits F E (Fin (m + 1) → F) a` is the
automorphism "multiplication by `a`" of `F^n` for `a ∈ E^×`.

A block shape `B : BlockShape (m + 1)` is an ordered composition `(B.size 0, …, B.size (t − 1))`
of `n` into `t = B.length` blocks, numbered from `0`. `B.startN x` (the Library's
`BlockShape.startN`) is the first coordinate after the blocks numbered below `x`, so the block
boundaries of `B` are the numbers `B.startN x` with `0 < x ≤ t`, the last one being `n`.
`blockIndex B k` is the zero-based number of the block containing the coordinate `k`.

The module `Langlands.BaseChange.CompositionParahoric` provides the composition lattice chain
`compositionChain hϖ B` of `B` in `F^n`, of period `t`: by `mem_compositionChain`, a vector `v`
lies in its lattice of index `i ∈ ℤ` if and only if `i ≤ (t − 1 − blockIndex B k) + t · ord(v_k)`
for every coordinate `k` with `v_k ≠ 0`. It also provides `L.mapUnit P` (the image chain
`(P L_i)_i`), the stabilizer `L.stabilizer` of a lattice chain `L` (the automorphisms mapping
each `L_i` onto some `L_{i + s}`, with `s` the shift `L.stabilizerValuation`, Library API of
`Langlands.BushnellKutzko`), the rotation `rotationUnit hϖ m` (the automorphism with matrix `ζ`:
ones on the superdiagonal and `ϖ` in the lower left corner), the predicate
`IsShiftPeriodic B s t'` (adding `s` to a coordinate `k` with `k + s < n` raises its block number
by `t'`, and if `k + s ≥ n` then the block number of `k + s − n` plus `t` equals the block number
of `k` plus `t'`), and `J0 F (blkOf B)`, the parahoric subgroup of `GL_n(F)` attached to `B`
(the unit group of the order of `compositionChain hϖ B`). For a block shape `α` of `s` and
`hN : e * s = n`, the module `Langlands.BaseChange.RepeatedBlockShape` defines
`repeatShape α e n hN`, written `α^e` below: the blocks of `α` repeated `e` times in order.

## Statement

`SubfieldParahoricFactorizationStatement` (universes of `F` and `E`) is the conjunction of:

1. if `C` and `D` are block shapes of `m + 1` and every block boundary of `C` is a block boundary
   of `D` (for every `0 < x ≤ C.length` there is `0 < y ≤ D.length` with
   `C.startN x = D.startN y`), then for every `i ∈ ℤ` there is `j ∈ ℤ` such that the lattice of
   index `i` of `compositionChain hϖ C` equals the lattice of index `j` of
   `compositionChain hϖ D` (`exists_compositionChain_lattice_eq`);
2. if every block of a block shape `D` of `m + 1` has size `f'`, then `IsShiftPeriodic D (k f') k`
   holds for every `k ≤ D.length` (`isShiftPeriodic_of_size_eq`);
3. if `E` acts `F`-linearly on `F^n`, every block of `D` has size `f'`, `E^×` normalizes
   `compositionChain hϖ D`, `α` is a block shape of `s` with `e s = n` and `f'` divides every
   block size of `α`, then `E^×` normalizes `compositionChain hϖ α^e`
   (`subfieldUnits_mem_stabilizer_repeatShape`);
4. if `E` acts `F`-linearly on `F^n`, every block of `D` has size `f`, `E^×` normalizes
   `compositionChain hϖ D`, `α` is a block shape of `s` with `e s = n`, and `g ∈ GL_n(F)` is such
   that `E^×` normalizes the image of `compositionChain hϖ α^e` under `g`, then `f` divides every
   block size of `α`, and `g = g' u` with `g'` an `E`-linear automorphism of `F^n` and
   `u ∈ J0 F (blkOf α^e)` (`dvd_and_exists_linearEquiv_mul_mem_J0`; the product is taken in the
   automorphisms of `F^n`, with `g` and `u` acting through their matrices).

The module also proves `mem_compositionChain_add_iff` (for `0 ≤ r < t` and `q ∈ ℤ`, `v` lies in
the lattice of index `q t + r` of `compositionChain hϖ C` if and only if every nonzero coordinate
`v_k` has `ord(v_k) ≥ q`, and `ord(v_k) ≥ q + 1` when `k ≥ C.startN (t − r)`),
`compositionChain_lattice_eq_of_startN_eq`, and, for a shape `D` with all blocks of size `f'`,
`startN_of_size_eq` (`D.startN y = y f'` for `y ≤ D.length`), `length_mul_of_size_eq`
(`D.length · f' = n`), `size_pos_of_size_eq` (`f' > 0`) and `blockIndex_of_size_eq`
(`blockIndex D k = ⌊k / f'⌋`).

## Proof

Part 1. Let `t = C.length` and `0 ≤ r < t`. In the criterion `mem_compositionChain` for the index
`q t + r`, the jump `j_k = t − 1 − blockIndex C k` lies in `[0, t)`, and the inequality
`q t + r ≤ j_k + t · ord(v_k)` holds if and only if `ord(v_k) ≥ q + 1`, or `ord(v_k) = q` and
`r ≤ j_k`. By the Library's `lt_startN_iff`, `r ≤ j_k` means `blockIndex C k < t − r`, that is,
`k < C.startN (t − r)`. This is `mem_compositionChain_add_iff`, which depends on `C` only through
`t` and the boundary `C.startN (t − r)`; so two shapes give the same lattice at indices
`q t + r` and `q t' + r'` whenever `C.startN (t − r) = D.startN (t' − r')`
(`compositionChain_lattice_eq_of_startN_eq`). For part 1, write `i = q t + r` with
`0 ≤ r < t` (Euclidean division), take `0 < y ≤ D.length` with `C.startN (t − r) = D.startN y`,
and set `j = q · D.length + (D.length − y)`.

Part 2. Induction on `y` with the Library's `startN_succ` gives `D.startN y = y f'`; the sizes add
up to `n` (`sum_eq`), so `D.length · f' = n`, and `f' > 0` since blocks are nonempty. The
Library's `blockIndex_spec` places a coordinate `c` in `[b f', (b + 1) f')` for
`b = blockIndex D c`, hence `b = ⌊c / f'⌋`. Shift-periodicity for the translation `k f'` is then
arithmetic: if `c + k f' < n`, then `⌊(c + k f') / f'⌋ = ⌊c / f'⌋ + k`; otherwise
`c = (c + k f' − n) + (D.length − k) f'` (using `D.length · f' = n` and `k ≤ D.length`), so
`⌊c / f'⌋ = ⌊(c + k f' − n) / f'⌋ + D.length − k`.

Part 3. Write `e s = n` and `s = f' n'` (`f'` divides `s = ∑ α_i`); then `D.length · f' = n`
gives `D.length = e n'`. Both chains are normalized by `ζ^s`: the chain of `α^e` because
`IsShiftPeriodic α^e s α.length` (`isShiftPeriodic_repeatShape` of `RepeatedBlockShape`), and the
chain of `D` because `IsShiftPeriodic D s n'` (part 2 with `k = n'`), both through
`rotationUnit_pow_mem_stabilizer` of `CompositionParahoric`. On `compositionChain hϖ D`, `ζ^s`
maps the lattice of index `i` onto that of index `i + n'` (`rotationUnit_pow_mem_compositionChain_iff`),
so its shift is `n'` (`stabilizerValuation_unique`).

Let `a ∈ E^×` and `ϖ_E` a uniformizer of `𝒪_E`. The lattices of `compositionChain hϖ D` are
`𝒪_E`-modules and form a chain over `𝒪_E` (`subfieldChain`) of period `n'`, since `e` times this
period is the period `D.length = e n'` over `𝒪_F` (`subfieldChain_period_mul_ramification` of
`SubfieldChainConjugacy`). The shift of `a` on `compositionChain hϖ D` is divisible by the shift
of `ϖ_E` (the Library's `StratumEquivalence.shift_uniformizer_dvd`), which is this period
(`RelativeSplitting.shift_uniformizer`); so it is `n' k` for some `k ∈ ℤ`
(`RelativeSplitting.shift_units`). The power `ζ^{s k}` has the same shift `k n'`
(`stabilizerValuation_zpow`), so `a` and `ζ^{s k}` map every lattice of `compositionChain hϖ D`
to the same lattice (`map_lattice_stabilizer`).

Every block boundary of `α^e` is a sum of block sizes of `α`, hence a positive multiple `y f'` of
`f'` at most `n`, so `y ≤ D.length`, and it equals `D.startN y` by part 2. Part 1 then shows that
every lattice of `compositionChain hϖ α^e` is a lattice of `compositionChain hϖ D`. On each such
lattice `a` acts as `ζ^{s k}`, which maps it to a lattice of `compositionChain hϖ α^e` because
`ζ^{s k}` lies in the stabilizer of that chain. Hence `a` lies in the stabilizer.

Part 4. Block `i` of `α^e` has size `α_i` for `i < α.length`. `subfieldResidueDegree_dvd_size` of
`SubfieldStandardChain`, applied to `α^e` and the image chain under `g`, gives `f ∣ α_i`. Part 3
with `f' = f` then shows that `E^×` normalizes `compositionChain hϖ α^e` itself, and
`exists_linearEquiv_mul_mem_J0` of `SubfieldChainConjugacy`, applied to this chain and its image
under `g`, gives `g = g' u`.

## Relation to the source

Waldspurger (VI 1) fixes a finite extension `F'/F` of ramification index `e`, residue degree `f`
and degree dividing `n`, puts `n' = n / ef` and `G' = GL(n', F')`, and fixes an `F`-linear
isomorphism `ψ : F'^{n'} → F^n` compatible with the lattice chains, `ψ(L_{i,G'}) = L_{if,G}`
for all `i`; it defines the embedding `i_ψ : G' → G`. The lattices `L_{if,G}` (`i ∈ ℤ`) form the
composition chain of the shape `D = (f, …, f)` with `n / f = e n'` blocks, and the lattices
`L_{i,G'}` are `𝒪_{F'}`-modules with `ϖ_{F'} L_{i,G'} = L_{i + n', G'}`. So, if `F'` acts on
`F^n` through `ψ`, `F'^×` normalizes `compositionChain hϖ D`: this is the hypothesis of parts 3
and 4 with `E = F'`, and `i_ψ(G')` is then the group of `E`-linear automorphisms of `F^n`.

His lemma VI 3 assumes that `ψ` is compatible with the lattice chains and that `p ∤ e`, where `p`
is the residue characteristic of `F`. It takes `δ ∈ F'^×` that is `F'/F`-cuspidal (VI 2: `v_{F'}(δ)`
is prime to `e` and the residue of `δ^e ϖ_F^{-v_{F'}(δ)}` generates the residue field of `F'` over
that of `F`), `γ'` in the first congruence subgroup `I^1_{G'}` of the Iwahori subgroup of `G'` (its
elements have diagonal coefficients `≡ 1` modulo `ϖ_{F'} 𝒪_{F'}`), `α ∈ P(n/e)` and `g ∈ G`; it
puts `γ = δ γ'` and `d = v_{F'}(δ)`, and supposes that `g^{-1} i_ψ(γ) g` lies in `ζ^{nd/e} I_{α^e}`.
Writing `β = α^e` with `t` blocks, its proof uses all of these hypotheses to show that
`g L^β_{i,G}` is stable under `𝒪_{F'}` (step (1)) and that
`ϖ_{F'} g L^β_{i,G} = g L^β_{i + t/e, G}` (step (4)), so that `F'^×` normalizes the chain
`g L^β`. The condition `γ' ∈ I^1_{G'}` gives `γ'^{p^s} → 1`, hence step (2):
`γ'^{p^s} g L^β_{i,G} = g L^β_{i,G}` for large `s`. The condition `p ∤ e` and the cuspidality of
`δ` make suitable powers of `δ`, normalized by powers of `ϖ_F`, an `𝒪_F`-basis of `𝒪_{F'}` (step
(1)), and allow the choice of `h` with `p^s d h ≡ 1 mod e` (step (4)). From (1) and (4) the proof
obtains `g' ∈ G'` and `α' ∈ P(n')` with `g L^β_{i,G} = g' L^{α'}_{i,G'}` for all `i` (step (5)),
deduces `α = f α'` from `dim_{k_F} k_{F'} = f`, and uses the compatibility of `ψ` to get
`L^β_{i,G} = L^{α'}_{i,G'}`. By (5), `g'^{-1} g L^β_{i,G} = L^β_{i,G}` for every `i`, so
`g'^{-1} g` belongs to `I_{α^e}`, the subgroup of `G` fixing each lattice of `L^β` (I 7); hence
`α = f α'` and `g ∈ i_ψ(G') I_{α^e}`. The group `I_{α^e}` is not the stabilizer `L.stabilizer`
of the setting, which also contains elements shifting the chain, such as `ϖ` times the identity.

Part 4 is this conclusion. Its hypotheses correspond to those of the source as follows. The
shape identity `e s = n` is the source's `α ∈ P(n/e)`. That `E^×` normalizes the standard chain
`compositionChain hϖ (f, …, f)` is supplied by the compatibility of `ψ`, as explained above. That
`E^×` normalizes the image chain `g L^β` is what the source proves in steps (1) and (4), from the
hypotheses of VI 3 listed above: `p ∤ e`, the cuspidality of `δ`, `γ' ∈ I^1_{G'}` and the coset
condition on `g^{-1} i_ψ(γ) g`. The Lean theorem takes these two normalizations as inputs; it does
not involve `δ`, `γ'` or the coset condition. The first assertion of part 4 is `α = f α'`, and the
second is `g ∈ i_ψ(G') I_{α^e}`, with `J0 F (blkOf α^e)` the group `I_{α^e}`
(`CompositionParahoric`). After step (5) the source uses the compatibility of `ψ` to identify
`L^β_{i,G}` with the standard chain `L^{α'}_{i,G'}` of `G'`, which is an `𝒪_{F'}`-chain. In the
Lean proof, part 3 instead derives the normalization of the chain of `α^e` by `E^×` from that of
the chain of `(f, …, f)` and from `f ∣ α_i`: the chain of `α^e` is then a coarsening of the chain
of `(f, …, f)` (part 1), whose lattices each element of `F'^×` moves as some power of `ζ^{n/e}`
does. Instead of comparing `g L^β` with a standard chain `L^{α'}_{G'}` of `G'` as in step (5),
the proof compares `g L^β` with `L^β` directly through `SubfieldChainConjugacy`. The
module does not prove steps (1) and (4), the existence of a compatible `ψ` (for which see part 5
of `SubfieldStandardChainStatement`), or the definition of the standard chains of `G'`.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), VI 1 (the compatible isomorphism `ψ` and `i_ψ`,
printed p. 883) and VI 3 (the lemma and its proof, steps (1)–(5) and the conclusion
`α = f α'`, `g ∈ i_ψ(G') I_{α^e}`, printed pp. 883–885).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
