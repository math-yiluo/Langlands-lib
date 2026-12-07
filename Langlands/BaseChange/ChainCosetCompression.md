# Compression of coordinate chain cosets

The module `Langlands.BaseChange.ChainCosetCompression` shows that a chain coset of coordinate
lattices (in the sense of `Langlands.BaseChange.DiagonalChainCoset`) with antitone jumps depends
only on the order of the jump values, replaces the jumps by those of the composition chain of the
*level shape*, and, when the number of coordinates in each residue class is periodic, identifies
the chain coset with a coset `ζ^{ν s} J0 F (blkOf C)` of a parahoric subgroup. Its summary
statement is `Langlands.BaseChange.ChainCosetCompressionStatement`, proved by
`Langlands.BaseChange.chainCosetCompression`.

## Setting

The notation is that of `DiagonalChainCoset`. For a period `T : ℕ`, jumps `r : Fin n → ℤ` and a
shift `k : ℤ`, `chainCoset hϖ T r k` is the set of `x ∈ GL_n(F)` with `x Λ_i = Λ_{i+k}` for all
`i`, where `Λ_i` is the lattice of `v ∈ Fⁿ` with `i ≤ r_p + T · ord(v_p)` whenever `v_p ≠ 0`.
`jumpCount T r i` is the number of coordinates `p` with `r_p ≡ i (mod T)`. For a block shape `C`
of `m + 1`, `compositionJumps C p = C.length - 1 - blockIndex C p` are the jumps of the
composition chain of `C` (Waldspurger's chain `L^α_i` of I 7), `J0 F (blkOf C)` is the parahoric
subgroup of `C` and `ζ = iwahoriRotation hϖ m`.

New definitions (namespace `Langlands.BaseChange.ChainCosetCompression`):

* `levelCuts g`: the cuts `i` between coordinates `i` and `i + 1` with `g i ≠ g (i + 1)`.
* `levelShape g : BlockShape N`: the block shape with these cuts, so that its blocks are the
  maximal intervals of coordinates on which `g` is constant (`cuts_levelShape`).
* `levelValue g j`: the value of `g` on the `j`-th block of `levelShape g`, counted from the
  last block (the block with composition jump `j`).
* `periodicExtension hL T lv`: the extension of `lv : Fin L → ℤ` to `ℤ` by
  `φ (j + L q) = lv j + T q` for `0 ≤ j < L`.
* `upperCount r v`, `valueCount r u`, `periodCount r T τ`: the numbers of coordinates with
  `v ≤ r_p`, with `r_p = u`, and `Σ_{0 ≤ i < τ} jumpCount T r i`.

`IsShiftPeriodic C s t` (Library, `CompositionParahoric`) says that moving a coordinate `s`
places to the right raises its block index by `t`, and lowers it by `C.length - t` when the move
wraps around. `IsMinimalRepresentative B C w` (Library, `WeylDefinitions`) says that
`w` is increasing on each block of `B` and `w⁻¹` is increasing on each block of `C`; that is, `w` is
the minimal representative of its double coset in `W_C \ S_n / W_B` (equivalently, `w⁻¹` is the
minimal representative of `W_B w⁻¹ W_C`).

## Statement

`ChainCosetCompressionStatement` (universe `u` of the field) asserts:

1. (`blockIndex_levelShape_eq_iff`) for antitone `g : Fin N → ℤ`, two coordinates `a, b` lie in
   the same block of `levelShape g` if and only if `g a = g b`;
2. (`jumpCount_periodic_gcd`) if `jumpCount T r (y + k) = jumpCount T r y` for all `y`, then
   `jumpCount T r (y + gcd(k, T)) = jumpCount T r y` for all `y`;
3. (`antitone_restrictedJumps`) if `IsMinimalRepresentative B C w`, then for every block `i` of
   `B` the function `a ↦ compositionJumps C (w (B.index i a))` is antitone with values in
   `[0, C.length)`;

and, for every nonarchimedean local field `F` with uniformizer `ϖ`:

4. (`chainCoset_eq_of_strictMono`) if `r = φ ∘ r'` for a strictly monotone `φ : ℤ → ℤ` with
   `φ (x + L) = φ x + T` and `φ (x + k') = φ x + k` for all `x`, then
   `chainCoset hϖ T r k = chainCoset hϖ L r' k'`;
5. (`compression`, `mem_chainCoset_iff_rotation`) let `r : Fin (m + 1) → ℤ` be antitone with
   values in `[0, T)`, where `T = e τ`, and let `jumpCount T r` be `τ`-periodic. Then there are
   `s, τ' : ℕ` with `s ≤ m + 1`, `e s = m + 1`, `(levelShape r).length = e τ'` and
   `IsShiftPeriodic (levelShape r) s τ'`, such that for every `ν ∈ ℤ`
   * `chainCoset hϖ T r (ν τ) = chainCoset hϖ C.length (compositionJumps C) (ν τ')` with
     `C = levelShape r`, and
   * `x ∈ chainCoset hϖ T r (ν τ)` if and only if `(ζ^{ν s})⁻¹ x ∈ J0 F (blkOf C)`.

Item 5 forces `e ≥ 1`, since `e s = m + 1`.

## Proof

* Item 1. By the Library's `blockIndex_eq_iff_cut_sides`, `a` and `b` lie in the same block
  exactly when every cut lies on the same side of both; for `a ≤ b`, when no cut `i` satisfies
  `a ≤ i < b`. If no cut lies there, `g` is constant on
  `[a, b]` by induction on the distance. If a cut `i` lies there, `g i > g (i + 1)` since `g` is
  antitone, so `g a ≥ g i > g (i + 1) ≥ g b`.
* The values of `r` and the composition jumps of the level shape. With `C = levelShape r`,
  `compositionJump_levelShape_eq_iff` and `compositionJump_levelShape_lt_iff` (from item 1 and
  `blockIndex_monotone`) show that the composition jump of `a` determines `r a` and that larger
  composition jumps carry larger values. Hence `levelValue r` is well defined
  (`levelValue_compositionJump`) and strictly increasing (`levelValue_strictMono`).
* Item 4. `MatBound hϖ T r d X` compares `r_q + d` with `r_p + T c`; under the hypotheses these
  are `φ (r'_q + d')` and `φ (r'_p + L c)` (`add_mul_of_add` iterates the translation property),
  and strict monotonicity of `φ` turns the comparison into the one for `(L, r', d')`
  (`matBound_iff_of_strictMono`). Applied to `d = k` and `d = -k`, this gives the equality of
  chain cosets.
* Item 2. The integers `c` with `jumpCount T r (y + c) = jumpCount T r y` for all `y` form an
  additive subgroup of `ℤ` containing `k` and `T` (`jumpCount_add_period`); it contains their
  gcd by Bézout.
* Item 3. The first clause of `IsMinimalRepresentative` makes `a ↦ w (B.index i a)` strictly
  increasing; `blockIndex C` is monotone (`blockIndex_monotone`) and
  `compositionJump C = Fin.rev ∘ blockIndex C` reverses the order.
* Item 5, compression. Let `L = C.length` and `φ = periodicExtension hL T (levelValue r)`. Since
  `levelValue r` is strictly increasing with values in `[0, T)`, `φ` is strictly monotone
  (`periodicExtension_strictMono`), `φ (x + L) = φ x + T` (`periodicExtension_add`) and
  `r a = φ (compositionJumps C a)`. The range of `φ` is the set of `y` with `r_a ≡ y (mod T)`
  for some `a`, that is with `jumpCount T r y > 0`; by `τ`-periodicity it is invariant under
  translation by `τ`. A strictly monotone map `ℤ → ℤ` whose range is invariant under translation
  by `τ` intertwines some translation `τ''` with it (`exists_translate`: `φ⁻¹(φ(x) + τ)` is a
  strictly monotone bijection of `ℤ`, hence a translation). Iterating `e` times gives
  `φ (x + e τ'') = φ x + T = φ (x + L)`, so `e τ'' = L` and `τ'' = τ' ≥ 0`.

  The shift `s` comes from `shift_of_periodic`. Counting by levels, `upperCount r v` decreases
  by `periodCount r T τ` when `v` increases by `τ` inside `[0, T]`, because the number of
  coordinates with values in a window of length `τ` is the sum of `jumpCount` over the window
  (`valueCount_eq_jumpCount`), which is the same for every window (`window_const`);
  `upperCount_window` iterates this. With `s = periodCount r T τ`, this gives `e s = m + 1` and,
  since an antitone `r` is determined by `upperCount r` (`lt_upperCount_iff`),
  `r_{a + s} = r_a - τ` when `a + s ≤ m` and `r_{a + s - (m + 1)} = r_a - τ + T` otherwise. Writing
  `r = φ ∘ compositionJumps C`, using `φ (x - τ') = φ x - τ` and `φ (x + L) = φ x + T`, and
  cancelling `φ` by injectivity translates these into the two clauses of
  `IsShiftPeriodic C s τ'`. Finally item 4 with `k = ν τ` and `k' = ν τ'` gives the equality of
  chain cosets.
* Item 5, rotation. `DiagonalChainCoset.rotation_inv_mul_mem_J0_iff` identifies
  `(ζ^{ν s})⁻¹ x ∈ J0 F (blkOf C)` with membership in the chain coset of the composition jumps of
  `C` with shift `ν τ'` for shift-periodic `C` with `s ≤ m + 1`.

The summary theorem `chainCosetCompression` collects these results; the rotation clause is
derived from the `s` and `τ'` produced by `compression`.

## Relation to the source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme
fondamental*, Canadian J. Math. 43 (1991), 852–896, I 7 (the lattices `L^α_i`, printed p. 854)
and IV 3, proof of the lemma, formulas (2)–(4) (printed pp. 864–865).

In the proof of IV 3 (i), for a fixed diagonal block `j`, Waldspurger notes that the column
`(b_ij)_i` of a table `b` is a partition of `λ_j` "generalized in that zero terms are allowed,
which matters little", defines lattices of `V_j` by analogy with the lattices `L^β_i`, and states that the
restriction of the chain `L^β` to `V_j` is that chain (printed p. 864). For an element `ℓ_j`
satisfying condition (3) he uses that `t(β) = e t(α)` and `gcd(d, e) = 1` to replace the
periodicity of the column under `d t(α)` by periodicity under `t(α)`, which is condition (4); when
it holds, the column is `(a_j)^e` and condition (2) (ii) becomes `ℓ_j ∈ ζ^{λ_j d/e} I_{(a_j)^e}`
(printed p. 865). In the present notation:

* item 3 says that the jumps of the chain `L^β` (with `β` the shape `C` and `λ` the shape `B`),
  pulled back by `w` and restricted to a block of `B`, are antitone jumps in `[0, t(β))`, so that
  they describe the restricted chain. Here `w` is the inverse of a representative in the source's
  set `W'` (printed p. 863): `w⁻¹` is minimal in `W_λ w⁻¹ W_β`, as the source's representatives
  are minimal in `W_L w W_{L(β)}`;
* items 1 and 4 and the first part of item 5 make precise "zero terms matter little": the chain
  coset only depends on the order of the jump values, and the jumps can be replaced by those of
  the level shape, which drops the zero parts;
* item 2, applied with `k = d t(α)` and `T = e t(α)`, is the gcd step leading to condition (4);
* item 5 is the passage from condition (4) to the coset `ζ^{λ_j d/e} I_{(a_j)^e}` of the
  parahoric subgroup of the block. The count `jumpCount T r i` is the exponent of the index of
  consecutive lattices `[Λ_i : Λ_{i+1}]` of the restricted chain. Since `L_i` puts the last `i`
  parts in `ϖ𝔬` (I 7), this is `b_{t(β)-i, j}` in the source (indices mod `t(β)`): the column
  `b_{•j}` read in reverse order, which does not affect `τ`-periodicity; the shape
  `levelShape r` with `IsShiftPeriodic … s τ'` is the source's repetition `(a_j)^e`, and
  `e s = m + 1` is the divisibility `e ∣ λ_j`. The source passes from (4) to the coset directly;
  the proof above through the periodic extension `φ` is the formal version.

The source works in characteristic zero; the module holds over every nonarchimedean local field.
Items 1–3 do not involve the field, and nothing in the module uses the Haar measure.

Not covered by this module: the bijection between the tables `b ∈ M(β, λ)` satisfying (4) and
`M(α, μ)`, the counting of cosets and the indices `[K_L : L ∩ J_w]`, the measures in formula (5),
and the assembly of IV 3 (i).
