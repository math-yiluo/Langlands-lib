# Unipotent and Levi subgroups of an ordered family of idempotents

The module `Langlands.BushnellKutzko.IdempotentBlockFactorization` (namespace
`Langlands.BushnellKutzko.IdempotentBlocks`) works in an arbitrary ring `A` with a complete
family `ε 0, …, ε (n - 1)` of orthogonal idempotents (`CompleteOrthogonalIdempotents ε`). It
defines the block upper unipotent, block lower unipotent and block Levi subgroups of `Aˣ`,
proves an Iwahori factorization for groups of the form `P = 1 + I`, and studies the block
diagonal units `d = ∑ i, ε i t^{a i}` and their conjugation action.

## Definitions

- `UpperFrom ε m x`: the blocks `ε i x ε j` of `x` vanish whenever `j < i + m`. For `m = 0`
  this is block upper triangularity, for `m = 1` strict block upper triangularity.
- `upperUnipotent hε`: the units `g` with `g - 1` strictly block upper triangular.
- `lowerUnipotent hε`: `upperUnipotent` of the reversed family `ε ∘ Fin.rev`
  (`CompleteOrthogonalIdempotents.finRev`), that is, the units with `g - 1` strictly block lower
  triangular.
- `blockLevi ε`: the units commuting with every `ε i`.
- `diagonalUnit hε ht a` for a unit `t` commuting with every `ε i` and `a : Fin n → ℤ`: the
  unit `∑ i, ε i t^{a i}`, with inverse `∑ i, ε i t^{-a i}`.

## Results

### Block grading

- `UpperFrom.mono`, `upperFrom_zero_mem`, `UpperFrom.add`, `UpperFrom.neg`, `UpperFrom.sub`,
  `UpperFrom.sum`: `UpperFrom ε m` is antitone in `m` and closed under the additive operations.
- `sum_blocks hε x`: `x = ∑ i, ∑ j, ε i x ε j`.
- `upperFrom_zero_one`, `UpperFrom.mul`: `1` is upper triangular and heights add under
  multiplication. Hence `eq_zero_of_upperFrom` (height `n` means zero), `upperFrom_pow` and
  `pow_eq_zero_of_upperFrom_one` (`x^n = 0` for strictly upper triangular `x`).
- `upperFrom_inv_sub_one`: if `g - 1` is strictly upper triangular, so is `g⁻¹ - 1`.

### Subgroups

- `mem_upperUnipotent`: `g ∈ upperUnipotent hε` if and only if `ε i (g - 1) ε j = 0` for
  `j ≤ i`; `mem_lowerUnipotent`: the same for `i ≤ j`; `mem_blockLevi` unfolds `blockLevi`.
- `upperFrom_conj_of_commute`, `conj_mem_upperUnipotent`, `conj_mem_lowerUnipotent`:
  conjugation by an element of `blockLevi ε` preserves the grading and the two unipotent
  subgroups.

### Iwahori factorization

Let `P` be a subgroup of `Aˣ` and `I` an additive subgroup of `A` with `g ∈ P ↔ g - 1 ∈ I`,
closed under multiplication, stable under left and right multiplication by every `ε i`, and
such that `1 + x` is a unit for `x ∈ I`.

- `exists_elimination_step`: let `e, p, f` be orthogonal idempotents with `e + p + f = 1` such
  that `I` is preserved by left and right multiplication by `e` and by `p` (this lemma does not
  use stability under the family `ε`, only these two conditions). For `m ∈ P` commuting with `f`,
  there are `u, l ∈ P` with `u - 1 ∈ e A p`, `l - 1 ∈ p A e` and `u⁻¹ m l⁻¹` commuting with `p`.
- `sum_lt_add_add_sum_gt`, `sum_mul_eq_zero_of_notMem`, `commute_of_sub_one_eq`,
  `mem_upperUnipotent_of_corner`, `mem_lowerUnipotent_of_corner`: the idempotents below, at
  and above an index `k` sum to `1`; a unit `g` with `g - 1 = a (g - 1) b` commutes with every
  `c` with `c a = 0 = b c`; a unit `u` with `u - 1 = (∑_{i<k} ε i)(u - 1) ε k` is block upper
  unipotent, and symmetrically for lower unipotents.
- `exists_upper_levi_lower_aux`, `exists_upper_levi_lower`: every `g ∈ P` is `u m l` with
  `u ∈ P ⊓ upperUnipotent hε`, `m ∈ P ⊓ blockLevi ε` and `l ∈ P ⊓ lowerUnipotent hε`.
- `exists_lower_levi_upper`: every `g ∈ P` is `l m u` with factors in the same three
  intersections.

### Block diagonal units

- `sum_mul_sum_of_commute`, `mul_sum_of_orthogonal`, `sum_mul_of_orthogonal`: products of
  block diagonal sums whose coefficients commute with the idempotents.
- `diagonalUnit_val`, `diagonalUnit_inv` (`d⁻¹ = diagonalUnit hε ht (-a)`),
  `mul_diagonalUnit`, `diagonalUnit_mul` (`ε i d = d ε i = ε i t^{a i}`),
  `diagonalUnit_mem_blockLevi`.
- `block_diagonalUnit_conj`: `ε i (d x d⁻¹) ε j = t^{a i} (ε i x ε j) t^{-a j}`.
- `diagonalUnit_conj_mem`: let `I` be an additive subgroup stable under taking blocks, under
  left multiplication by `t` and under conjugation by the powers of `t`. If the blocks
  `ε i x ε j` of `x ∈ I` vanish whenever `a i < a j`, then `d x d⁻¹ ∈ I`.
- Contraction (section `Contraction`, for `P` and `I` with `g ∈ P → g - 1 ∈ I` and
  `g - 1, g⁻¹ - 1 ∈ I → g ∈ P`, and `I` as in `diagonalUnit_conj_mem`):
  `diagonalUnit_conj_mem_of_blocks`; for antitone `a`, `diagonalUnit_conj_mem_upper`
  (`d (P ∩ U) d⁻¹ ⊆ P ∩ U`), `diagonalUnit_conj_mem_levi` (`d (P ∩ M) d⁻¹ ⊆ P ∩ M`, any `a`)
  and `diagonalUnit_inv_conj_mem_lower` (`d⁻¹ (P ∩ U⁻) d ⊆ P ∩ U⁻`).

## Proof

`upperFrom_inv_sub_one`: with `x = g - 1` nilpotent of order at most `n`, the inverse of
`g = 1 + x` is the geometric sum `∑_{k<n} (-x)^k`, which is upper triangular, and
`g⁻¹ - 1 = -x g⁻¹`.

`exists_elimination_step` is one step of Gaussian elimination. The corner `p m p` equals
`p v` for the unit `v = 1 + p (m - 1) p`, which commutes with `p`; it lies in `P` because
`p (m - 1) p ∈ I` by stability of `I` under multiplication by `p`. With `w = v⁻¹ ∈ P`, the
element `w p` is a two-sided inverse of `p m p` in the corner `p A p`, and multiplication by
`w = 1 + (w - 1)` preserves `I` since `I` is closed under multiplication. Put
`z = e m p (w p)` and `z' = (w p) m e`; then `z² = z'² = 0`. Since `e p = p e = 0`, these are
`z = e (m - 1) p w p` and `z' = w p (m - 1) e`, which lie in `I` by stability of `I` under
multiplication by `e`, `p` and `w`. The elements `u = 1 + z`,
`l = 1 + z'` are units of `P` with `u⁻¹ = 1 - z`, `l⁻¹ = 1 - z'`. Because `m` commutes with
`f`, the blocks `f m p` and `p m f` vanish, and a direct computation gives
`(u⁻¹ m l⁻¹) p = p m p = p (u⁻¹ m l⁻¹)`.

`exists_upper_levi_lower_aux` is an induction on `k`: if `g ∈ P` commutes with `ε i` for all
`i ≥ k + 1`, apply `exists_elimination_step` with `e = ∑_{i<k} ε i`, `p = ε k` and
`f = ∑_{i>k} ε i`. Its stability hypotheses hold because `I` is stable under left and right
multiplication by each `ε i`: this gives the condition for `p = ε k` directly, and for the sum
`e` because `I` is an additive subgroup. The units `u` and `l` obtained lie in the upper and lower unipotent
subgroups (`mem_upperUnipotent_of_corner`, `mem_lowerUnipotent_of_corner`) and commute with the
`ε i`, `i > k` (`commute_of_sub_one_eq`), so `u⁻¹ g l⁻¹` commutes with `ε i` for all `i ≥ k`
and the induction hypothesis applies. `exists_upper_levi_lower` is the case `k = n`, and
`exists_lower_levi_upper` follows by applying it to `g⁻¹` and inverting.

`diagonalUnit_conj_mem` decomposes `d x d⁻¹` into its blocks (`sum_blocks`) and uses
`block_diagonalUnit_conj`: a block with `a i < a j` vanishes, and otherwise
`t^{a i} y t^{-a j} = t^m (t^{a j} y t^{-a j})` with `m = a i - a j ≥ 0`, which lies in `I` by
the three stability hypotheses. The contraction lemmas apply this to `g - 1` and `g⁻¹ - 1`.
For antitone `a`, `a i < a j` forces `j < i`, so the blocks of strictly upper triangular
elements vanish there; for Levi elements, `a i < a j` forces `i ≠ j`, and
`ε i y ε j = y ε i ε j = 0`. For the lower unipotent case, `d⁻¹ = diagonalUnit hε ht (-a)` and
`-a` is monotone.

## Relation to the literature

The factorization `P = (P ∩ U)(P ∩ M)(P ∩ U⁻)` is the classical Iwahori decomposition of
congruence-type subgroups relative to a parabolic subgroup, proved by Gaussian elimination;
compare C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), `bushnell-kutzko-1993-admissible-dual-gln`, (7.1.14)–(7.1.15), printed
pp. 213–214 (PDF page = printed page + 12), for the groups `H^1`, `J^1` and `J` of a simple
stratum. The module `Langlands.BushnellKutzko.IdempotentIwahoriFactorization` proves a two-block
version for groups `U(𝔄) ∩ R` under a radical-corner condition on the idempotent; the version
here allows any number of blocks and instead requires `P = 1 + I` with `I` stable under the
idempotents. The contraction lemmas concern the element `d` of BK93 (5.2.8), printed p. 171:
conjugation by `d` maps `P ∩ U` and `P ∩ M` into themselves and conjugation
by `d⁻¹` maps `P ∩ U⁻` into itself.
