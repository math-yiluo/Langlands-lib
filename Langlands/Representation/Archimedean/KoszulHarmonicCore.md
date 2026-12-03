# Values of harmonic forms with coefficients in a regular weight family

This module contains the representation-theoretic core of the proof of
`SpecialUnitaryRegularHarmonicStatement`. Let `f` satisfy `IsRegularWeightFamily f l` on a
finite-dimensional complex inner product space `W`, let `A ⊆ Fin n` be a block, and let `g`
be an alternating `W`-valued function of `r` index pairs supported on `A × Aᶜ`. Suppose the
Koszul differential and the slotwise contraction of `g` vanish as in the hypotheses `hd`
and `hd'` of `IsGLFamily.kostantOp_formOp_eq` (`KoszulKostantIdentity`). Then every value of
`g` lies in the sum `isoSum A f l r` of block isotypic subspaces indexed by the degree equation
below (`IsRegularWeightFamily.mem_isoSum_of_harmonic`). For `A` and its complement these sums
are orthogonal unless the degrees add up to `|A| |Aᶜ|`
(`IsRegularWeightFamily.eq_zero_of_mem_isoSum_compl`).

For the abelian nilradical spanned by the `E_{ab}` with `a ∈ A` and `b ∉ A`, the estimate is
the restriction on coefficient values supplied by the extremal-weight argument in Kostant's
theorem on `𝔲`-cohomology (Knapp–Vogan, *Cohomological Induction and Unitary Representations*,
1995, Theorem 4.139, printed pp. 307–308). The extremal-weight step uses
`sum_sq_le_and_eq_of_isMajorizedBy` (`WeightMajorizationSquare`) in the role of Lemma 4.140
and the argument after it (printed pp. 308–309). Kostant's identity and positivity of the
inner product give the restriction for arbitrary harmonic forms. All declarations are in
namespace `Langlands.Archimedean`. Write `Δ_{ij} = formOp f i j`, `⟨y⟩ = tupleWeight y`,
`ρ^A = blockRank A`, `ρ = blockRank univ` (so `ρ_i = n - 1 - i`), and `i ∼ j` for `SameBlock A i j`.

## Alternating forms

`IsAltForm.apply_eq_zero_of_not_injective`: an alternating function vanishes at a tuple with a
repeated entry (the transposition of the two positions fixes the tuple).

## Isotypic sums

- `isoSum A e l r = ⨆_{π} blockIsotypic A e (l ∘ π)`, over the permutations `π` of `Fin n` with
  `∑_{a ∈ A} (ρ^A_a - ρ_{π a}) = r`.
- `mem_isoSum_of_mem_hwSpace`: a block highest weight vector of such a weight `l ∘ π` lies in
  `isoSum A e l r`.
- `IsGLFamily.apply_mem_isoSum`: `isoSum A e l r` is stable under the block operators `e_{ij}`,
  `i ∼ j` (each `blockIsotypic` is, by `apply_mem_lowerSpan` and `hwSpace_stable`).
- `sameBlock_compl`, `lowerIter_compl`, `blockIsotypic_compl`: the blocks of `A` and `Aᶜ` are the
  same, so `blockIsotypic Aᶜ e ν = blockIsotypic A e ν`.

## Sums over forms

`formInner_sum_right`, `formInner_zero_right`: linearity of `formInner` in the second argument.

## Extremal weights

- `strictAnti_add_blockRank`: `l + ρ` is strictly decreasing when `l` is.
- `IsRegularWeightFamily.exists_perm_of_apply_ne_zero` (**extremal weights**): let `g` have
  weight `μ` for `Δ`, be alternating and block-supported, with
  `blockValue A μ = blockValue univ l`. If `g y ≠ 0`, there is a permutation `π` with
  `μ + ⟨y⟩ = l ∘ π` and `ρ^A - ⟨y⟩ = ρ ∘ π`.

  Proof: `y` is injective (`IsAltForm.apply_eq_zero_of_not_injective`) and consists of pairs in
  `A × Aᶜ`. The value `g y ≠ 0` has weight `ν = μ + ⟨y⟩` (`mem_wt_formOp_iff`), which is
  majorized by `l` (`isMajorizedBy_of_mem_wt`), and `κ = ρ^A - ⟨y⟩` is majorized by `ρ`
  (`isMajorizedBy_blockRank_sub_tupleWeight`). Since `ν + κ = μ + ρ^A`, the equality of block
  values gives `∑ (ν + κ)² = ∑ (l + ρ)²` (`sum_sq_add_blockRank`, and `∑ μ = ∑ l` from
  `∑ ⟨y⟩ = 0`). The equality case of `sum_sq_le_and_eq_of_isMajorizedBy` gives `π`.
- `IsRegularWeightFamily.tupleWeight_eq_of_apply_ne_zero`: under the same hypotheses, two
  tuples `y`, `y'` with `g y ≠ 0`, `g y' ≠ 0` have `⟨y⟩ = ⟨y'⟩`. The permutation is determined
  by `(l + ρ) ∘ π = μ + ρ^A`, since `l + ρ` is injective.
- `IsRegularWeightFamily.apply_mem_isoSum_of_raising` (**highest weight forms**): if moreover
  `Δ_{ij} g = 0` for all `i ∼ j`, `i < j`, then every `g y` lies in `isoSum A f l r`. For
  `g y ≠ 0` with `π` as above, `g y` has weight `l ∘ π`. In
  `(Δ_{ij} g) y = f_{ij} (g y) + ∑_m slotOp i j (…) (y m)` every argument-action term reads `g`
  at a tuple of weight `⟨y⟩ + rootVec i j ≠ ⟨y⟩` (`tupleWeight_update`), where `g` vanishes by
  the previous item. So `f_{ij} (g y) = 0`, and `g y` is a block highest weight vector. Finally
  `ρ^A_a - ρ_{π a} = ⟨y⟩_a` sums over `a ∈ A` to `r` (`sum_tupleWeight_of_forall`).

## Depth induction

- `IsRegularWeightFamily.apply_mem_isoSum_of_depth` (**depth induction**): if `g` has weight `μ`
  for `Δ`, is alternating and block-supported, and `kostantOp A Δ g = blockValue univ l · g`,
  then every `g y` lies in `isoSum A f l r`. Induction on `N` with
  `weightDepth μ < -D + N`, `D = ∑_{ν ∈ formBox l r} |weightDepth ν|`.
  - `N = 0`: `μ ∉ formBox l r`, so `g = 0` (`IsRegularWeightFamily.mem_formBox_of_apply_ne_zero`).
  - Step: for `i ∼ j`, `i < j`, the form `Δ_{ij} g` has weight `μ + rootVec i j` of smaller depth
    and satisfies the same hypotheses (`IsGLFamily.apply_mem_wt`, `IsAltForm.formOp`,
    `IsBlockSupported.formOp`, `IsGLFamily.commute_kostantOp`), so its values lie in
    `isoSum A f l r`. By `IsGLFamily.kostantOp_apply_of_mem_wt`,
    `blockValue univ l · g = blockValue A μ · g + 2 S` with `S = ∑_{i ∼ j, i < j} Δ_{ji} Δ_{ij} g`.
    If `blockValue A μ ≠ blockValue univ l`, then `g` is a multiple of `S`, whose values lie in
    `isoSum A f l r` (`formOp_apply`, `IsGLFamily.apply_mem_isoSum`, `slotOp_mem`). Otherwise
    `S = 0`, and `formInner g S = ∑ formInner (Δ_{ij} g) (Δ_{ij} g)` (`formInner_formOp`) forces
    every `Δ_{ij} g` to vanish (`eq_zero_of_sum_formInner_self`); conclude by
    `IsRegularWeightFamily.apply_mem_isoSum_of_raising`.
- `IsRegularWeightFamily.apply_mem_isoSum_of_kostantOp`: the same without a weight hypothesis,
  by decomposing `g = ∑_{μ ∈ formBox l r} formProj f μ g`
  (`IsRegularWeightFamily.sum_formProj`); each component satisfies the hypotheses
  (`IsGLFamily.commute_formProj_kostantOp`).

## Main results

- `IsRegularWeightFamily.mem_isoSum_of_harmonic` (**values of harmonic forms**): for `g`
  alternating, supported on tuples of pairs in `A × Aᶜ`, and satisfying `hd` and `hd'`, every
  value `g y` lies in `isoSum A f l r`. Kostant's identity `IsGLFamily.kostantOp_formOp_eq`,
  with the Casimir value given by the field `casimir` of `IsRegularWeightFamily`, gives the hypothesis of the previous item.
- `IsRegularWeightFamily.eq_zero_of_mem_isoSum_compl` (**degree constraint**): if
  `r + t ≠ |A| |Aᶜ|`, a vector lying in `isoSum A f l r` and in `isoSum Aᶜ f l t` is `0`. The two
  sums are orthogonal. By `blockIsotypic_compl` both are sums of block isotypic subspaces for the
  same blocks, and those of distinct weights are orthogonal (`inner_eq_zero_of_mem_blockIsotypic`).
  A common weight `l ∘ π = l ∘ π'` forces `π = π'` (`l` is injective). Then the two length
  conditions add up to `∑_{a ∈ A} ρ^A_a + ∑_{b ∉ A} ρ^{Aᶜ}_b - ∑_k ρ_{π k} = r + t`, and the
  left side is `|A| |Aᶜ|` by `sum_blockRank_add_sum_blockRank_compl`.
