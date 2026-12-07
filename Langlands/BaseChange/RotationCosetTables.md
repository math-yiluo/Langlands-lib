# The constant term of a rotation coset as a sum over tables

The module `Langlands.BaseChange.RotationCosetTables` proves the final form of Waldspurger's
lemma IV 3. The constant term of the normalized characteristic function of a rotation coset
`ζ^{d s} I_{α^e}` along a parabolic subgroup `P(e μ)` is, against every linear form on the Levi
subgroup invariant under `L ∩ K`, a sum over the tables `a ∈ M(α, μ)` of pure tensors of
rotation tests on the blocks (part (i)). Along a parabolic subgroup `P(λ)` with a part of `λ`
not divisible by `e`, every such linear form vanishes on it (part (ii), in a weaker form than the
source's).

## Setting

Let `F` be a nonarchimedean local field with valuation ring `𝒪_F` and uniformizer `ϖ` (`hϖ`).
Write `K_n = GL_n(𝒪_F)` (`standardMaximalCompact F n`). For a block shape `X` of `n`,
`I_X = J0 F (blkOf X)` is its standard parahoric subgroup, and `t(X) = X.length` is its number of
blocks. `blockRotation hϖ n` is the Iwahori rotation `ζ_n` of `GL_n(F)`: it is
`iwahoriRotation hϖ m` for `n = m + 1` and `1` for `n = 0`.

For a block shape `α` of `s` and `e s = m + 1` (`hN`), `C = α^e` is `repeatShape α e (m + 1) hN`.
For a block shape `μ` of `k` with `e k = m + 1` (`hk`) and `e > 0` (`he`), the block shape
`e μ` is `scaleShape μ e (m + 1) hk he`: it has the parts `e μ_j` of `μ` multiplied by `e`.

For a block shape `B` of `m + 1`, `P = L U` is the standard parabolic subgroup of `B`, with
`L = ∏_j GL_{B_j}(F)` (`B.Levi F`). `φ^P` is the normalized constant term
`normalizedParabolicConstantTerm F B φ`. A linear form `D : Distribution (B.Levi F)` is
*invariant under `L ∩ K`* if `D(ψ ∘ Ad(l)⁻¹) = D(ψ)` whenever the block-diagonal matrix of `l`
lies in `K_{m+1}`. For functions `g_j` on the blocks, `SchwartzBruhat.piTensor g` is
`ℓ ↦ ∏_j g_j(ℓ_j)`.

`Tables X Y` (module `MinimalRepresentativeTables`) is the set of tables
`b : Fin t(X) → Fin t(Y) → ℕ` with row sums the parts of `X` and column sums the parts of `Y`.
For `X = α` and `Y = μ` this is the source's set `M(α, μ)`. For a table `a ∈ Tables α μ` and a
column `j`, `periodicColumn α μ a e j` is the composition `(a_j)^e` of `e μ_j`: its `i`-th term,
for `i < e t(α)`, is `a_{i mod t(α), j}`. `periodicShape α μ a e j` is the block shape of this
composition with its zero parts removed (`genShape` of the module `MinimalRepresentativeTables`).

## Statement

The module defines the *rotation test*

`rotationCosetTest hϖ X k = [K_n : K_n ∩ I_X] · 1_{ζ_n^k I_X}`

on `GL_n(F)`, for a block shape `X` of `n` and `k ∈ ℤ`. Its support `ζ_n^k I_X` is compact and
open (`isCompact_rotationCoset`, `isOpen_rotationCoset`).

`RotationCosetTablesStatement` (universe `u` of the field) asserts, for every nonarchimedean
local field `F` and uniformizer `ϖ`:

1. (`rotationCosetTest_apply`) `rotationCosetTest hϖ X k x = [K_n : K_n ∩ I_X]` if
   `ζ_n^{-k} x ∈ I_X`, and `0` otherwise.
2. (`distribution_constantTerm_eq_sum_tables`, part (i)) Let `e s = m + 1`, `e k = m + 1`,
   `e > 0`, `d` coprime to `e`, `C = α^e` and `B = e μ`. Let
   `φ(x) = [K_{m+1} : K_{m+1} ∩ I_C]` if `ζ^{-d s} x ∈ I_C` and `0` otherwise, with
   `ζ = iwahoriRotation hϖ m`. Then every linear form `D` on `L` invariant under `L ∩ K`
   satisfies

   `D(φ^P) = ∑_{a ∈ Tables α μ} D(⊗_j rotationCosetTest hϖ (periodicShape α μ a e j) (d μ_j))`.

   The `j`-th factor is a function on `GL_{e μ_j}(F)`.
3. (`distribution_constantTerm_eq_zero`, part (ii)) Let `e s = m + 1`, `d` coprime to `e`,
   `C = α^e`, `φ` as in item 2, and `B` any block shape of `m + 1`. If some part `B_j` is not
   divisible by `e`, then `D(φ^P) = 0` for every linear form `D` on `L` invariant under `L ∩ K`.

In items 2 and 3, `φ` is a hypothesis with prescribed values. It is a multiple of the indicator of
a compact open set, so it exists.

### Further declarations

* `chainCoset_eq_rotationCoset` is item 5 of `RotationCosetLeviBlocksStatement`, stated on
  `GL_n(F)` for every `n > 0` with `blockRotation`. Let `r : Fin n → ℤ` be antitone with values in
  `[0, T)`, `T = e τ`, and let the counts `jumpCount T r` be `τ`-periodic. Then the chain subgroup
  of `(T, r)` is `I_{levelShape r}`, and for some `s` with `e s = n` the chain coset of
  `(T, r, ν τ)` is `ζ_n^{ν s} I_{levelShape r}` for every `ν ∈ ℤ`.
* `jumpCount_periodic_iff`: for `v : Fin T → ℕ` with `T = e τ > 0`, the counts of
  `stepJumps v` are `τ`-periodic iff `v_i = v_{i mod τ}` for all `i < T`. `sum_mod_eq` is the
  identity `∑_{i < e τ} f(i mod τ) = e ∑_{r < τ} f(r)`.
* `extendTable α μ hN hk he a` is the table `b ∈ Tables (α^e) (e μ)` with
  `b_{i,j} = a_{i mod t(α), j}`. `restrictTable` takes the first `t(α)` rows of a table
  `b ∈ Tables (α^e) (e μ)` whose rows are `t(α)`-periodic. The two maps are mutually inverse
  (`restrictTable_extendTable`, `extendTable_restrictTable`), and `extendTable` is injective
  (`extendTable_injective`).
* `restrictedJumps B C w i` is `a ↦ compositionJumps C (w (B.index i a))`, the jumps of the
  lattice chain of `C` pulled back by `w` to the `i`-th block of `B`. `IsPeriodicBlock B C τ w i`
  states that the counts `jumpCount t(C) (restrictedJumps B C w i)` are `τ`-periodic.
  `isPeriodicBlock_iff` says that, for a minimal representative `w` and `C = α^e`, the `i`-th
  block is `t(α)`-periodic iff the `i`-th column of the table of `w` (`tablesEquiv`) is
  `t(α)`-periodic.
* `distribution_constantTerm_eq_sum_periodic`: for any block shape `B` of `m + 1`, `d` coprime to
  `e` and `φ`, `D` as in item 3,

  `D(φ^P) = ∑_{w ∈ MinimalRepresentatives B C} D(⊗_i f_{w,i})`,

  where `f_{w,i}` is `rotationCosetTest hϖ (levelShape (restrictedJumps B C w i)) (d ⌊B_i / e⌋)`
  if the `i`-th block of `w` is `t(α)`-periodic and `0` otherwise.

## Proof

*Item 1.* This is the definition of the rotation test as an indicator function.

*Periodic blocks.* Item 3 of `RotationCosetLeviBlocksStatement`
(`distribution_constantTerm_eq_sum_piTensor`) writes `D(φ^P)` as `∑_w D(⊗_i g_{w,i})` for any
functions `g_{w,i}` that are `[K_{B_i} : K_{B_i} ∩ H_{w,i}]` times the indicator of the chain coset
of `(t(C), restrictedJumps B C w i, d t(α))`, with `H_{w,i}` the chain subgroup of the same jumps.
`distribution_constantTerm_eq_sum_periodic` applies it with `g_{w,i} = f_{w,i}` and checks the
hypothesis block by block. `ChainCosetCompression.antitone_restrictedJumps` gives that the
restricted jumps are antitone with values in `[0, t(C))`. If the block is periodic,
`chainCoset_eq_rotationCoset` with `T = t(C) = e t(α)`, `τ = t(α)` and `n = B_i > 0` gives
`H_{w,i} = I_{levelShape r}` and `s'` with `e s' = B_i`, so `⌊B_i / e⌋ = s'`. The chain coset is
then `ζ^{d s'} I_{levelShape r}`, and `f_{w,i}` has the required values. If the block is not
periodic, `chainCoset_eq_empty_of_not_periodic` (from `gcd(d, e) = 1`) shows the chain coset is
empty, and `f_{w,i} = 0` has the required values.

*Item 3.* Let `B_j` not be divisible by `e`. In each term of
`distribution_constantTerm_eq_sum_periodic` the `j`-th block is not periodic: otherwise
`chainCoset_eq_rotationCoset` would give `e s' = B_j`. So the `j`-th factor is `0`, the pure
tensor is `0` (`piTensor_eq_zero`), and `D` is linear.

*Item 2.* Start from `distribution_constantTerm_eq_sum_periodic` with `B = e μ`. A term whose
`w` has a non-periodic block vanishes as in item 3, so the sum runs over the `w` with all blocks
periodic (`Finset.sum_filter_of_ne`). By `isPeriodicBlock_iff` these are the `w` whose table
`tablesEquiv B C w ∈ Tables (α^e) (e μ)` has `t(α)`-periodic rows. The column `i` of the table of
`w` restricts the jumps: `MinimalRepresentativeTables.restrictedJumps_eq_stepJumps` gives
`restrictedJumps B C w i = stepJumps (column i)`, and `jumpCount_periodic_iff` turns periodicity
of the counts into periodicity of the column. The map `a ↦ (tablesEquiv B C)⁻¹ (extendTable a)`
is a bijection from `Tables α μ` onto these `w` (`Finset.sum_bij`). It lands there by
`extendTable_periodic`. It is injective because `extendTable` and `tablesEquiv` are. It is onto
because a periodic table is `extendTable` of its first `t(α)` rows (`extendTable_restrictTable`).
For `w` corresponding to `a`, the `j`-th column of the table of `w` is `periodicColumn α μ a e j`.
So the level shape of `restrictedJumps B C w j = stepJumps (periodicColumn α μ a e j)` is
`genShape (periodicColumn α μ a e j) = periodicShape α μ a e j`, and `⌊e μ_j / e⌋ = μ_j`. The
term of `w` is therefore the term of `a` in item 2.

## Relation to the source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme
fondamental*, Canadian J. Math. 43 (1991), 852–896: IV 1 (printed p. 862) for the functions,
the statement of lemma IV 3 (printed p. 863), and the end of its proof (printed p. 865).

In IV 1, `f^{d,e}_α` is the characteristic function of `ζ^{d n/e} I_{α^e}` divided by
`mes(I_{α^e})`, on `GL_n(F)` with `e | n` and `α ∈ P(n/e)`. With the probability Haar measure
on `K`, `mes(I)^{-1} = [K : I]`, so `φ` of item 2 is `f^{d,e}_α` with `n = m + 1` and
`n/e = s`. Lemma IV 3 assumes `e ≥ 1`, `e | n` and `gcd(d, e) = 1`, and takes `α ∈ P(n/e)` and
`λ ∈ P(n)` with `P = P(λ)`, `L = L(λ)`. In this module `λ` is the block shape `B`, and `e | n`
is `e s = m + 1`.

* (i) If `λ = e μ` with `μ ∈ P(n/e)`, then
  `(f^{d,e}_α)^P ~_{K_L} ∑_{a ∈ M(α, μ)} ⊗_j f^{d,e}_{(a_j)}`, where `(a_j)` is the evident
  partition of `μ_j` and `f^{d,e}_{(a_j)}` is a function on `GL(λ_j, F)`. On `GL_{e μ_j}(F)`,
  `f^{d,e}_{(a_j)}` is the normalized characteristic function of `ζ^{d μ_j} I_{(a_j)^e}`, that is
  `rotationCosetTest hϖ (periodicShape α μ a e j) (d μ_j)`. The relation `f ~_{K_L} f'` means
  that `f - f'` is annihilated by every distribution on `L` invariant under conjugation by
  `K_L = L ∩ K` (IV 3, first lines, with `L` in place of `G`). Item 2 is this statement.
* (ii) If there is no `μ` with `λ = e μ`, then `(f^{d,e}_α)^P = 0`. No such `μ` exists exactly
  when some part of `λ` is not divisible by `e`. Item 3 proves the weaker statement that every
  linear form on `L` invariant under `L ∩ K` vanishes on `φ^P`. The module does not prove that the
  function `φ^P` itself is zero.

At the end of the proof (printed p. 865) Waldspurger notes that condition (4) forces `e | λ_j`
for every `j`, which gives (ii) through formula (1). For `λ = e μ` he notes that the tables
`b ∈ M(β, λ)`, `β = α^e`, satisfying (4) are in bijection with `M(α, μ)`, by taking the first
`t(α)` rows of `b`, and that the column `(b_j)` of the table associated with `a` is `(a_j)^e`.
In this module these steps are `isPeriodicBlock_iff`, `extendTable` and `restrictTable`, and the
identity `periodicShape α μ a e j = levelShape (restrictedJumps B C w j)`. The zero parts of
`(a_j)^e` are removed in `periodicShape`, since `I_{(a_j)^e}` does not depend on them. The
earlier steps of the proof, formula (1), conditions (3) and (4) and formula (5), are the
modules `RotationCosetConstantTerm` and `RotationCosetLeviBlocks`.

The source assumes characteristic zero. The module holds over every nonarchimedean local field.
