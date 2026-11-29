# Weighted sums over the blocks of a standard parabolic subgroup

The module `Langlands.Representation.Archimedean.RealLanglandsDominanceClasses` collects the
combinatorics of block decompositions used to compare the exponents of two real standard
modules along central scalings of standard Levi subgroups. Everything is in the namespace
`Langlands.Archimedean.RealLanglandsDominance`. The results are elementary and internal to the
Library: they concern the block sizes `sz : Fin c → ℕ`, the class `cls sz p` of a position `p`
and the first position `start sz i` of the block `i` from `RealLeviChartIntegralStatement`,
and the concatenation `flat dss` and sizes `sz dss` of a family of lists of real blocks from
`RealLeviSlices`.

## Results

### Classes as counts

- `start_succ_eq`: `start sz (i + 1) = start sz i + sz i`.
- `start_cls_le`: a position `p` lies in its block, `start(cls p) ≤ p < start(cls p) + sz(cls p)`.
- `lt_cls_iff`: `i < cls sz p` if and only if the block `i` ends at or before `p`, that is
  `start sz (i + 1) ≤ p`.
- `cls_val_eq_card`: the class of `p` is the number of blocks ending at or before `p`.
- `sum_fin_ite_le`: `∑_{p < N} [m ≤ p] f(p) = ∑_{m ≤ l < N} f(l)`.
- `sum_cls_mul` (weighted sums as tail sums): with `N = ∑ sz i`,
  `∑_{p < N} cls(p) f(p) = ∑_i ∑_{start(i+1) ≤ l < N} f(l)`.
- `start_le_sum`: `start sz k ≤ ∑ sz i` for every `k`.

### Real parts of the position exponents

`expDev ds l` is the real part of the position exponent `realPositionExponent ds l` minus the
block exponent `realPositionBlockExponent ds l`. It vanishes at a character block, and equals
`|w|/2` and `−|w|/2` at the two positions of the real induction of a character of `ℂ^×` of
weight `w`.

- `sum_expDev_append`, `sum_expDev_eq_zero`: the deviations sum to `0` over the positions of
  every initial segment of whole blocks, in particular over all positions.
- `realRank_flatten_take`, `exists_flat_eq_append`: the end `start (sz dss) (i + 1)` of the
  class `i` is the rank of the initial segment `dss 0 ++ ⋯ ++ dss i` of `flat dss`.
- `sum_cls_mul_expDev`: `∑_p cls(p) expDev(flat dss, p) = 0`, by `sum_cls_mul` and the two
  previous items.
- `scaleExponent_re_flat`: for `es = flat dss`, the exponent `scaleExponent (sz dss)` of
  `RealLanglandsDominanceAsymptotics` computed from the real parts of the position exponents
  of `es` equals the one computed from its block exponents.

### Inserting empty classes

`ext dss k` extends a family `dss : Fin c → List RealBlock` by empty lists beyond `c`;
`padN dss j M` is the family indexed by `ℕ` obtained by inserting `M` empty lists after the
class `j`, and `pad dss j M : Fin (c + M) → List RealBlock` its restriction.

- `start_eq_sum`, `start_eq_sum_ext`, `start_pad`: `start` of the sizes of a family is the sum
  of the ranks of the first `k` lists of any extension of it by empty lists.
- `sum_padN`: the first `k` padded lists have the same total rank as the first `k`, `j + 1`
  or `k − M` original lists, according as `k ≤ j + 1`, `j + 1 < k ≤ j + 1 + M` or `k > j + 1 + M`.
- `sum_sz_pad`, `flat_pad`: inserting empty classes (`j < c`) changes neither the total size
  nor the concatenation.
- `sum_cls_pad` (weighted sums after the insertion): for `j < c`,
  `∑_p cls_{pad}(p) f(p) = ∑_p cls(p) f(p) + M ∑_{start(j+1) ≤ l < N} f(l)`.
- `mem_padN`, `tie_pad`: if the block exponents are constant on each class and strictly
  decrease from one class to a later one, the same holds after the insertion.

### Uniqueness of the tie classes

- `card_cls_eq`: the block `i` has `sz i` positions.
- `classValue t hne i` is the value of `t` at the first position of the (nonempty) block `i`;
  under the hypotheses that `t` is constant on each block (`hconst`) and strictly decreases
  from one block to a later one (`hstrict`), `classValue_cls` and `classValue_strictAnti`
  show that it is the value of `t` on the block and that it is strictly antitone.
- `image_eq`, `card_image_eq`: the values of `t` on the positions `< n = ∑ sz i` are the
  `classValue`s, and there are exactly `c` of them.
- `cls_eq_card_gt`: the class of `p` is the number of values of `t` larger than `t(p)`.
- `sz_eq_card`: `sz i` is the number of positions `l < n` with exactly `i` larger values.
- `exists_eq_sz` (uniqueness): let `t₁, t₂ : ℕ → ℝ` agree on the positions below `n`. Two
  decompositions of these positions into nonempty classes, `sz₁` with `t₁` constant on each
  class and strictly decreasing from a class to a later one, and `sz₂` with the same property
  for `t₂`, have the same number of classes and the same class sizes.

## Proofs

`lt_cls_iff` compares `p` with the ends of the blocks using `start_cls_le` and the
monotonicity `start_succ_le`; `cls_val_eq_card` identifies the filtered set with `Iio (cls p)`.
`sum_cls_mul` writes `cls(p)` as a sum of indicator functions by `cls_val_eq_card`, exchanges
the two sums and applies `sum_fin_ite_le`.

`sum_expDev_append` is an induction on the initial segment: a character block contributes
`0`, and an induction block contributes `|w|/2 − |w|/2 = 0`. `sum_cls_mul_expDev` expands the
weighted sum into tail sums by `sum_cls_mul`; each tail sum is the total sum minus the sum
over an initial segment of whole blocks, and both vanish. `scaleExponent_re_flat` unfolds
`scaleExponent sz t = ∑_p cls(p) (−t(p) + (N − 1)/2 − p)`. Subtracting the exponent formed
from the block exponents from the one formed from the real parts of the position exponents
cancels the common shift `(N − 1)/2 − p` and leaves `−∑_p cls(p) expDev(flat dss, p)`, which
vanishes by `sum_cls_mul_expDev`.

`sum_padN` is an induction on `k` with a case split on the position of `k` relative to `j` and
`j + M`. `sum_cls_pad` applies `sum_cls_mul` to both sides; the tail sums for the padded
family split into the first `j + 1` classes (unchanged), the `M` inserted classes (each with
the tail sum from `start(j + 1)`) and the remaining classes, which are the original classes
after `j` reindexed by `Finset.sum_Ico_add'`. `flat_pad` identifies the list of padded classes
with `take (j+1) ++ replicate M [] ++ drop (j+1)` elementwise.

For the uniqueness, `cls_eq_card_gt` is the image of `Iio (cls p)` under the strictly antitone
`classValue`. Hence the class sizes `sz_eq_card` and the number of classes `card_image_eq` are
determined by the values of `t` on the positions `< n`, which gives `exists_eq_sz`.
