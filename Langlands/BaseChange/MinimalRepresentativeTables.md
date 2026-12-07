# Minimal double coset representatives and tables

The module `Langlands.BaseChange.MinimalRepresentativeTables` proves that minimal double coset
representatives of two block shapes correspond to tables of natural numbers with prescribed row and
column sums. It also describes, for a minimal representative, the blocks and the jumps of the
composition chain restricted to a block through the corresponding column of the table. This is the
combinatorial part of the proof of Waldspurger's lemma IV 3: the bijection between `M(β, λ)` and
the set `W'` of minimal representatives, and the description of the lattices `L_i^{β,j}` by the
generalized partition `(b_{ij})_i` of `λ_j`. The module contains no group theory.

## Setting

A block shape `B : BlockShape n` is an ordered composition `n = B_1 + ⋯ + B_t` with positive parts
(`B.length = t`, `B.size i = B_i`). `B.index i a` is the `a`-th coordinate of the `i`-th block,
and `blockIndex B x` is the block containing the coordinate `x`. A permutation `w` of `Fin n` is a
*minimal representative* of `B` and `C` (`IsMinimalRepresentative B C w`, module
`Langlands.Representation.Geometric.WeylDefinitions`) when `w` increases on every block of `B` and
`w⁻¹` increases on every block of `C`. `MinimalRepresentatives B C` is the type of these
permutations.

The module introduces the following definitions.

* For `v : Fin T → ℕ` with `∑ i, v i = N` (`hv`), cut `Fin N` into consecutive segments of sizes
  `v 0, …, v (T - 1)`, some possibly empty. `stepIndex v hv a : Fin T` is the index of the segment
  containing `a`. It is the first component of `finSigmaFinEquiv⁻¹ a`.
* `stepJumps v hv a = T - 1 - stepIndex v hv a`, as an integer. It is the decreasing step function
  with value `T - 1 - i` on the `i`-th segment.
* `Tables X Y`, for block shapes `X` of `p` and `Y` of `q`, is the type of tables
  `b : Fin X.length → Fin Y.length → ℕ` with row sums `∑ j, b i j = X.size i` and column sums
  `∑ i, b i j = Y.size j`. This is Waldspurger's set `M(X, Y)`. It is finite.
* `blockTable B C w i j` is the number of coordinates `a` of the `j`-th block of `B` with
  `w (B.index j a)` in the `i`-th block of `C`. `tableOf B C w : Tables C B` is this table with
  its row and column sums.
* `genShape v hv : BlockShape N` is `levelShape (stepJumps v hv)`. Here `levelShape g` (module
  `ChainCosetCompression`) is the block shape whose blocks are the maximal intervals on which `g`
  is constant. So the blocks of `genShape v hv` are the nonempty segments: `genShape v hv` is the
  composition `v` with its zero parts removed.

## Statement

`MinimalRepresentativeTablesStatement` is the conjunction of the following.

1. For block shapes `B` and `C` of `n`, the map `w ↦ tableOf B C w` from `MinimalRepresentatives B C`
   to `Tables C B` is bijective.
2. If `w` is a minimal representative of `B` and `C`, then for every block `j` of `B`,
   `a ↦ blockIndex C (w (B.index j a))` equals `stepIndex` of the `j`-th column
   `i ↦ blockTable B C w i j`.
3. If moreover `n = m + 1`, the restricted jumps `a ↦ compositionJumps C (w (B.index j a))` equal
   `stepJumps` of the `j`-th column. Here `compositionJumps C` (module `DiagonalChainCoset`) takes
   the value `t(C) - 1 - i` on the `i`-th block of `C`.
4. For `v : Fin T → ℕ` with sum `N`, `y : ℤ` and `i : Fin T` with `i ≡ T - 1 - y (mod T)`,
   `jumpCount T (stepJumps v hv) y = v i`. Here `jumpCount T r y` (module `DiagonalChainCoset`)
   is the number of coordinates `p` with `r p ≡ y (mod T)`.
5. Two coordinates lie in the same block of `genShape v hv` if and only if they lie in the same
   segment, that is, `stepIndex v hv a = stepIndex v hv b`.
6. For every block shape `X` of `n`, `genShape X.size X.sum_eq = X`.

The theorem `minimalRepresentativeTables` proves the statement. The bijection of item 1 is also
available as the equivalence `MinimalRepresentativeTables.tablesEquiv B C`, with
`tablesEquiv_apply` giving its underlying table.

In the source, `λ = B`, `β = C`, and the table `b ∈ M(β, λ)` has entries `b_{ij}` indexed by the
blocks `i` of `β` and `j` of `λ`. Items 3 and 4 together say that the jump count of the restricted
jumps of the `j`-th block at `y` is `b_{i,j}` with `i ≡ t(β) - 1 - y (mod t(β))`, counting the
blocks of `β` from `0`.

## Proof

*Segments.* `finSigmaFinEquiv` sends `⟨i, k⟩` to `segmentStart v i + k`, where `segmentStart v i`
is the total size of the segments before `i` (`val_finSigmaFinEquiv`). It is therefore strictly
increasing for the lexicographic order on pairs (`finSigmaFinEquiv_lt_iff`). The same holds for
`B.indexEquiv` (`indexEquiv_lt_iff`). Hence `stepIndex v hv` is monotone, and its fiber over `i`
has `v i` elements (`card_stepIndex_eq`).

*Uniqueness of step functions.* Let `κ : Fin N → Fin T` be monotone. For each `i` the set
`{a | κ a < i}` is an initial segment. So `κ a < i` holds exactly when `a` is smaller than the
number of `a'` with `κ a' < i`, which is the sum of the fiber sizes over `i' < i`
(`lt_card_filter_iff`, `card_filter_lt_eq_sum`). Two monotone maps with the same fiber sizes thus
satisfy the same inequalities `κ a < i`, and they are equal (`eq_of_monotone_of_card`). In
particular a monotone map with fiber sizes `v` is `stepIndex v hv` (`eq_stepIndex`).

*Items 2 and 3.* If `w` increases on the `j`-th block of `B`, then
`a ↦ blockIndex C (w (B.index j a))` is monotone, because `blockIndex C` is monotone. Its fiber
sizes are the entries of the `j`-th column by definition, so it is the step function of the column
(`blockIndex_eq_stepIndex`). Item 3 follows, since `compositionJumps C` is `blockIndex C` followed
by `i ↦ t(C) - 1 - i` (`restrictedJumps_eq_stepJumps`).

*Row and column sums.* Summing over the blocks of `B` and their coordinates is summing over
`Fin n` (`sum_index`), and the `i`-th block of `C` has `C.size i` coordinates
(`card_blockIndex_eq`). This gives the row and column sums of `blockTable B C w`
(`sum_blockTable_row`, `sum_blockTable_col`).

*Injectivity.* Let `w` be a permutation whose inverse increases on the blocks of `C`, and put
`κ = blockIndex C ∘ w`. Then `w y < w x` holds exactly when `κ y < κ x`, or `κ y = κ x` and
`y < x` (`lt_iff_of_inv_strictMono`). The value of `w x` is the number of `y` with `w y < w x`
(`val_eq_card`), so `w` is determined by `κ`. If two minimal representatives have the same table,
then by item 2 their maps `κ` agree on every block of `B`, hence everywhere, and the
representatives are equal (`eq_of_blockTable_eq`).

*Surjectivity.* Given a table `b` with column sums the sizes of `X` and row sums the sizes of `Y`,
`tablePerm X Y b` cuts the `j`-th block of `X` into consecutive segments of sizes `b 0 j, b 1 j, …`.
It cuts the `i`-th block of `Y` into consecutive segments of sizes `b i 0, b i 1, …`. It then sends
the `i`-th segment of the `j`-th block of `X`, in increasing order, onto the `j`-th segment of the
`i`-th block of `Y` (`tablePerm_apply`). This is the permutation of intervals in the sketch of
the source, read from the decomposition along `λ` to the decomposition along `β`. Its inverse is
`tablePerm Y X` of the transposed table (`tablePerm_symm`). By the lexicographic monotonicity of
`finSigmaFinEquiv` and of `X.indexEquiv`, `tablePerm X Y b` increases on every block of `X`
(`strictMono_tablePerm`). Applied to the transposed table, this shows that its inverse increases on
every block of `Y`, so it is a minimal representative (`isMinimalRepresentative_tablePerm`). The
coordinate `a` of the `j`-th block of `X` is sent into the block `stepIndex` of the `j`-th column
(`blockIndex_tablePerm`), so the table of `tablePerm X Y b` is `b` (`blockTable_tablePerm`). With
`X = B` and `Y = C` this proves item 1 (`tablesEquiv`).

*Item 4.* `stepJumps v hv a = T - 1 - stepIndex v hv a` lies in `[0, T)`. So it is congruent to `y`
modulo `T` exactly when `stepIndex v hv a = (T - 1 - y) mod T`. The number of such `a` is
`v ((T - 1 - y) mod T)` (`jumpCount_stepJumps`), and this is `v i` for every `i` in the same
residue class (`jumpCount_stepJumps_of_dvd`).

*Items 5 and 6.* `stepJumps v hv` is antitone (`stepJumps_antitone`). For an antitone function,
two coordinates lie in the same block of the level shape exactly when the function takes the same
value at them (`ChainCosetCompression.blockIndex_levelShape_eq_iff`). Since `i ↦ T - 1 - i` is
injective, this is item 5 (`blockIndex_genShape_eq_iff`). An interior position `i` is a cut of a
block shape exactly when `i` and `i + 1` lie in different blocks (`mem_cuts_iff_blockIndex_ne`,
from the Library's `blockIndex_eq_iff_cut_sides`). Since block shapes are determined by their cuts
(`BlockShape.cuts_injective`), a block shape is determined by the relation "lying in the same
block" (`eq_of_blockIndex_eq_iff`). For a block shape `X`, `blockIndex X` is monotone with fibers of
sizes `X.size`, so `stepIndex X.size X.sum_eq = blockIndex X` by uniqueness (`stepIndex_size`).
Item 5 then gives item 6 (`genShape_size`).

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme
fondamental*, Canad. J. Math. 43 (1991), 852–896, IV 3, proof of the lemma. Printed p. 863: the
set `W'` of elements of minimal length in their classes, and the bijection between `M(β, λ)` and
`W'` given by the permutation of intervals of the sketch. Printed p. 864: the generalized partition
`(b_{ij})_i` of `λ_j`, with zero parts allowed, and the lattices `L_i^{β,j}` of `V_j`. The source
describes the bijection by the sketch and does not give a proof. The proof above is the
implemented Lean proof. The source allows zero parts in the partitions `(b_{ij})_i`; `genShape`
is the block shape obtained by removing them.
