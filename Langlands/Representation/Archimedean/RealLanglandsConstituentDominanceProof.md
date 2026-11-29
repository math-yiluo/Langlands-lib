# Strict Langlands dominance for the constituents of a real standard module

Module: `Langlands.Representation.Archimedean.RealLanglandsConstituentDominanceProof`.

## What is proved

`Langlands.Archimedean.realLanglandsConstituentDominance :
RealLanglandsConstituentDominanceStatement.{uV}`.

`RealLanglandsConstituentDominanceStatement` is stated in the Library module
`Langlands.Representation.Archimedean.RealLanglandsConstituentDominance`
([RealLanglandsConstituentDominance.md](RealLanglandsConstituentDominance.md)). Let
`ds, es : List RealBlock` be in Langlands order (`IsRealLanglandsOrdered`) with
`realRank ds = realRank es = n`, and let `V : Type uV` with `ρ`, `π` be an irreducible admissible
real `(𝔤, K)`-module. Let `W` be a `(𝔤, K)`-stable subspace of the `O(n)`-finite standard module
`X(ds) = kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)` with `W ≠ ⊤`, let
`q : W → V` be a `(𝔤, K)`-subquotient map (`IsGKSubquotientMap`: surjective, `O(n)`- and
Lie-equivariant), and let `p : X(es) → V` be a nonzero real standard intertwiner. Then
`RealLanglandsStrictlyBelow es ds`: the lists of real block exponents repeated by rank have
equal sums, every initial sum for `es` is at most the one for `ds`, and some initial sum is
strictly smaller. The statement's page bases this formulation on Casselman (1989),
Proposition 4.9.

The theorem keeps every quantifier and the universe `uV` of the statement and adds no
hypotheses. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Notation

`t^xs l = realPositionBlockExponent xs l` is the real block exponent at the position `l`;
`es = flat dss` is the cut of `es` into its tie classes (`exists_tieClasses`), of sizes
`sz dss`, and `start (sz dss) (j + 1)` is the end of the class `j`. The auxiliary results are in
the namespace `Langlands.Archimedean.RealLanglandsDominance`.

## Auxiliary results of this module

- `tail_sum_le`: for `es = flat dss` cut into tie classes and `t^ds` nonincreasing on the
  positions `< n`, `∑_{start(j+1) ≤ l < n} (t^ds l − t^es l) ≤ 0` for every class `j`.
- `prefix_sum_le_at_start`: if the totals of `t^es` and `t^ds` over `l < n` agree and the tail
  sum after the end of the class `j` is `≤ 0`, then
  `∑_{l < start(j+1)} t^es l ≤ ∑_{l < start(j+1)} t^ds l`.
- `exists_start_eq_of_drop`: if `t^{flat dss}` drops at a position `0 < k < ∑ sz_i`
  (`t k < t (k − 1)`), then `k = start (j + 1)` for some class `j`.

## Proof

The proof combines the results of the modules `RealLanglandsDominanceCombinatorics`,
`RealLanglandsDominanceClasses` and `RealLanglandsDominanceCore`.

1. *Equal totals.* `sum_blockExponent_eq` gives `∑_{l<n} t^es l = ∑_{l<n} t^ds l`, comparing
   the scalars by which the identity matrix of `𝔤𝔩_n` acts through `p` and through `q`.
2. *Tail sums.* `tail_sum_le`: for `M : ℕ`, insert `M` empty classes after the class `j`
   (`pad dss j M`). This keeps the total size and the concatenation (`sum_sz_pad`,
   `flat_pad`) and the tie conditions (`tie_pad`), so the weighted inequality
   `weighted_le_of_eq` applies to the padded classes. By `sum_cls_pad` its left side is
   `A + M T`, where `A = ∑_p cls(p) (t^ds p − t^es p)` and `T` is the tail sum after the class
   `j`. If `T > 0`, a natural number `M > −A/T` (`exists_nat_gt`) gives `A + M T > 0`, a
   contradiction; so `T ≤ 0`.
3. *Initial sums at the ends of the classes.* `prefix_sum_le_at_start` splits both totals at
   `start (j + 1) ≤ n` (`start_le_sum`) and subtracts the tail inequality.
4. *Initial sums everywhere.* `t^es` and `t^ds` are nonincreasing on the positions `< n`
   (`realPositionBlockExponent_anti`, from the Langlands order). `prefix_le_of_boundaries`
   reduces the inequality of all initial sums `k ≤ n` to the positions `0 < k < n` where `t^es`
   drops. At such a position the classes of `k − 1` and `k` differ, because `t^es` is constant
   on classes (`const_of_tieClasses`), so the class of `k − 1` is smaller (`cls_mono`), and
   `k` is the end of the class `j` of `k − 1` (`lt_cls_iff`, `start_cls_le`, `start_succ_eq`):
   this is `exists_start_eq_of_drop`, and step 3 applies.
5. *Strictness.* Suppose `t^es l = t^ds l` for all `l < n`. Cut `ds` into its tie classes
   `dssD`. The two cuts consist of nonempty classes (`sz_pos`) on which the common exponent
   function is constant and across which it strictly decreases (`const_of_tieClasses`,
   `strict_of_tieClasses`), so they have the same number of classes and the same sizes
   (`exists_eq_sz`). Then `not_forall_eq_of_eq`, which uses `W ≠ ⊤`, contradicts the
   assumption.
6. `realLanglandsStrictlyBelow_of` turns the equal totals, the initial-sum inequalities for
   `k ≤ n` and the existence of a position where the exponents differ into
   `RealLanglandsStrictlyBelow es ds`.

The analytic input is in `RealLanglandsDominanceCore` (`weighted_le_of_eq`,
`not_forall_eq_of_eq`): both compare the growth along the central scalings of standard Levi
subgroups of the matrix coefficients reached through `W` and through `X(es)`, using the
modules `RealLanglandsDominanceTransfer`, `RealLanglandsDominanceAsymptotics` and
`RealLanglandsDominanceBound`.
