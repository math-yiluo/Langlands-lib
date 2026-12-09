# Chains of stable lattices in `D^m` and their alternating count

Let `K` be a nonarchimedean local field, `D` a finite-dimensional central division algebra over
`K` with uniformizer `ϖ` (`uniformizer K D`), and `m > 0`. Lattices in `D^m = Fin m → D`
(`IsLattice`), the standard lattices `Λ_s`, the right translate `L c = rmulLat m L c`, the image
`g L = latMap m g L` and the index `idx L = latIdx K D m L` are those of
`Langlands.Algebra.DivisionColumnLattices`, `Langlands.Algebra.DivisionLatticeChains` and
`Langlands.Algebra.DivisionLatticeIndex`.

Fix a matrix `Y ∈ M_m(D)`. The lattices `L` with `Y L ⊆ L` form a join-semilattice on which
`L ↦ L ϖ` is an order automorphism `σ` with `σ L < L`. Every orbit of `σ` has exactly one member
with index in a window `[j, j + m)`, and a set of orbits is a clique exactly when these
representatives form a cyclic chain. Assume now that some lattice is `Y`-stable and that only
finitely many `Y`-stable lattices have index in `[j, j + m)`. Then the semilattice is nonempty
and has finitely many orbits, and the theorem that the clique complex of the orbits of such an
automorphism has Euler characteristic one
(`Langlands.Combinatorics.orbitCliqueEulerCharacteristic`) applies. The result is an
alternating count, equal to `1`, of cyclic chains of `Y`-stable lattices with prescribed
indices. Both assumptions are needed: for `K = D = ℚ_p`, `m = 1` and `Y = p⁻¹` no lattice is
stable and the count is `0`, and for `Y = 0` in `M₂(ℚ_p)` the stable lattices
`p^k ℤ_p ⊕ p^{-k} ℤ_p` all have index `0`. For an element `Y` whose minimal polynomial has
integral coefficients a stable lattice exists
(`Langlands.Algebra.DivisionIntegralStableLattice`). This is the combinatorial step in
the computation of the elliptic orbital integrals of Euler–Poincaré functions on the Lie algebra
of an inner form of `GL_n` (Kottwitz, *Tamagawa numbers*, Ann. of Math. 127 (1988), §2, printed pp. 634–635, for the
group case). There, the cyclic chains with indices `j + t` correspond to the cosets `g P_t` of
the parahoric subgroup `P_t` with `g⁻¹ Y g` in the parahoric order `𝔄_t` and `deg g = j`.

## Statements

All declarations are in the namespace `Langlands.CentralDivision`.

Lattice operations:

- `rmulLat_rmulLat`: `(L c) c' = L (c c')`; `rmulLat_one`: `L 1 = L`; `rmulLat_mono`;
  `rmulLat_zpow_zpow`: `(L ϖ^k) ϖ^l = L ϖ^{k+l}`.
- `rmulLat_latMap_stdLattice_zero`: `(g Λ_0) ϖ^k = g Λ_{mk}`.
- `IsLattice.rmulLat_zpow`: `L ϖ^k` is a lattice if `L` is; `latIdx_rmulLat_zpow`:
  `idx (L ϖ^k) = idx L + m k`.
- `IsLattice.sup`: the sum `L ⊔ L'` of two lattices is a lattice.

Stable lattices and the shift:

- `StableLattice K D m Y`: the lattices `L` with `Y L ⊆ L`, as a subtype of the additive
  subgroups of `D^m`; it is a `SemilatticeSup` (the join is the sum `L + L'`).
- `latMap_rmulLat_le`: `Y L ⊆ L` implies `Y (L c) ⊆ L c`.
- `stableShift K D m Y`: the order automorphism `σ : L ↦ L ϖ`, with inverse `L ↦ L ϖ⁻¹`.
  `stableShift_apply_val`: `σ L = L ϖ`; `stableShift_zpow_apply`: `σ^k L = L ϖ^k` for `k ∈ ℤ`;
  `latIdx_stableShift_zpow`: `idx (σ^k L) = idx L + m k`.
- `stableShift_lt`: `σ L < L`; `exists_stableShift_pow_le`: for all `L, L'` some `σ^k L` with
  `k ∈ ℕ` lies in `L'`.

Window representatives (for the orbit relation `orbitSetoid σ`, and `orbitSetoid_rel_iff`
unfolding it):

- `InWindow K D m Y j L`: `j ≤ idx L < j + m`.
- `inWindow_zpow`: `σ^k L` is in the window for `k = -⌊(idx L - j)/m⌋`.
- `eq_of_inWindow`: two members of one orbit that both lie in the window are equal.
- `windowRep K D m Y j o`: the member of the orbit `o` in the window; `windowRep_inWindow`,
  `mk_windowRep` (its orbit is `o`) and `windowRep_mk` (it is `L` for `L` in the window).
- `finite_orbits`: if the window contains finitely many stable lattices, there are finitely
  many orbits.

Adjacency and chains:

- `ChainPair K D m L L'`: if `idx L ≤ idx L'` then `L ϖ ⊆ L' ⊆ L`. `chainPair_self` holds
  for right `𝒪`-stable `L`.
- `latIdx_lt_of_adjacent`: if `y < x` and `σ x < y` then `idx x < idx y < idx x + m`.
- `chainPair_of_orbitAdjacent`: if the orbits of two window members `L`, `L'` are adjacent in
  the sense of `OrbitAdjacent` (representatives `y < x` with `σ x < y`), then
  `ChainPair L L'`. `orbitAdjacent_of_chainPair`: conversely, if the orbits of `L` and `L'`
  are distinct and `ChainPair L L'` and `ChainPair L' L` hold, the orbits are adjacent.
- `stableChains K D m Y j t`: the finite sets `𝓛` of stable lattices with
  `{idx L - j : L ∈ 𝓛} = t` such that `ChainPair L L'` for all `L, L' ∈ 𝓛`.
  `inWindow_of_mem_stableChains`: for `t ⊆ {0, …, m - 1}` all members lie in the window.
- `windowIdx K D m Y j o = idx (windowRep j o) - j`, with values in `{0, …, m - 1}`
  (`windowIdx_mem_Ico`). `chainPair_windowRep`: the representatives of the orbits in a clique
  satisfy `ChainPair` pairwise. `card_image_windowIdx`: on a clique, `windowIdx` is injective.
- `ncard_stableChains`: for nonempty `t ⊆ {0, …, m - 1}` and the finite set `C` of cliques,
  the number of chains in `stableChains j t` is the number of cliques `S ∈ C` with
  `windowIdx`-image `t`.
- `cyclicTypes m`: the nonempty subsets of `{0, …, m - 1}`, as finite sets of integers.
- `sum_ncard_stableChains`: if some lattice is `Y`-stable and only finitely many `Y`-stable
  lattices have index in `[j, j + m)`, then
  `∑_{t ∈ cyclicTypes m} (-1)^{|t| - 1} · #(stableChains j t) = 1`.

## Proofs

The lattice operations are images of subgroups under additive maps, so they compose
(`AddSubgroup.map_map`). Every lattice is `g Λ_0` (`exists_eq_latMap_stdLattice_zero`), and
`(g Λ_0) ϖ^k = g (Λ_0 ϖ^k) = g Λ_{mk}` (`rmulLat_stdLattice`); this makes `L ϖ^k` a lattice
(`isLattice_latMap_stdLattice`) of index `deg g + mk = idx L + mk` (`latIdx_latMap`). For a sum
of lattices with `Λ_{mk} ⊆ L ⊆ Λ_{-mk}` and `Λ_{mk'} ⊆ L' ⊆ Λ_{-mk'}`, both bounds hold with
`max k k'`, and right `𝒪`-stability is `isRightIntegral_sup`. Stability under `Y` passes to
sums because images commute with sums, and to right translates because `Y` acts on the left.

The shift and its inverse multiply by `ϖ` and `ϖ⁻¹`; they are mutually inverse and monotone.
The formula for `σ^k` follows by induction on `k`, the inverse of `σ` being right
multiplication by `ϖ⁻¹`. `σ L ⊆ L` since `L` is right `𝒪`-stable and `ϖ ∈ 𝒪`, and
`σ L ≠ L` since the indices differ by `m > 0`. If `L ⊆ Λ_{-ma}` and `Λ_{mb} ⊆ L'`, then
`σ^{a+b} L ⊆ Λ_{-ma} ϖ^{a+b} = Λ_{mb} ⊆ L'`.

Writing `idx L - j = m q + r` with `0 ≤ r < m`, the lattice `σ^{-q} L` has index `j + r`. Two
members `L` and `σ^k L` of an orbit in the window have indices differing by `mk` with
`|mk| < m`, so `k = 0`. The window members map onto the orbits, so a finite window gives
finitely many orbits.

For `latIdx_lt_of_adjacent`, `x ϖ ⊆ y ⊆ x` gives `idx y = idx x + s` with `0 ≤ s ≤ m`
(`exists_latIdx_of_between`), and `s = 0` or `s = m` would give `y = x` or `y = x ϖ`. For
`chainPair_of_orbitAdjacent`, write the adjacent representatives as `x = σ^a L` and
`y = σ^b L'`. The inequalities `idx x < idx y < idx x + m`, with the indices of `L` and `L'` in
`[j, j + m)`, force `b - a ∈ {0, 1}`. If `b = a`, applying `σ^{-a}` gives `L' < L` and
`σ L < L'`, which is `ChainPair L L'`. If `b = a + 1`, then `idx L' < idx L` and `ChainPair L L'`
holds vacuously. Conversely, if `idx L ≤ idx L'` then `L' < L` and `σ L < L'`, both strict
because the orbits differ, so `x = L`, `y = L'` witness adjacency. If `idx L' ≤ idx L`, then
`L < L'` and `σ L' < L`, and `x = L`, `y = σ L'` witness it, since `σ L < σ L'`.

On a clique, two representatives of equal index satisfy `ChainPair` in both directions, so they
are equal, and so are their orbits. This shows `card_image_windowIdx`. For
`ncard_stableChains`, the map sending a clique `S` with `windowIdx`-image `t` to the set of
representatives of its orbits lands in `stableChains j t` by `chainPair_windowRep`. It is
injective because an orbit is recovered from its representative. It is surjective: a chain
`𝓛 ∈ stableChains j t` lies in the window, so its members are the representatives of their own
orbits, and these orbits are pairwise adjacent by `orbitAdjacent_of_chainPair`.

Finally, for `sum_ncard_stableChains`, the orbits are finite in number (`finite_orbits`), and
`orbitCliqueEulerCharacteristic` applies to the nonempty join-semilattice of stable lattices
with the automorphism `σ`. It gives `∑_S (-1)^{|S| - 1} = 1` over the cliques `S`. Grouping the
cliques by their `windowIdx`-image `t ∈ cyclicTypes m` (`Finset.sum_fiberwise_of_maps_to`), and
using `|t| = |S|` and `ncard_stableChains`, turns this sum into the stated one.
