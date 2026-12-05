# Diagonal support matrices from disjoint weak cuspidal supports

Kaplan, Lapid and Zou, §5.5 (Proposition 5.7 and Lemma 5.8, printed p. 1071), compute
Jordan–Hölder multiplicities in Jacquet modules of products by the geometric lemma. For the
Jacquet module along `B` of an induced representation `i_B(τ)`, `τ = (π₁ ⊗ ⋯ ⊗ πₖ)_ω`, the
lemma gives a filtration whose pieces are indexed by Weyl double-coset representatives; in the
coordinate form (Zelevinsky, §1.6) these are encoded by matrices of block sizes. For a piece
that contributes the inducing tensor `τ` itself, the weak cuspidal supports of the
intermediate factors of the piece form a matrix of multisets of weak equivalence classes whose
column sums and row sums are weak cuspidal supports of the factors `π j` and `π i`, and whose
row cuts are realized by Jacquet modules of the `π i`.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

The Library records this test as the predicate `IsKPSupportMatrix` (row, column and row-cut
conditions) and the multiplicity-one criterion as the statement
`KPJacquetInductionSupportCriterionStatement` (module
`KPJacquetInductionSupportCriterionStatement`): if every support matrix of the family `π` is
diagonal, then `τ` occurs with multiplicity one in the normalized Jacquet module along the
standard parabolic of `B`, applied both to the normalized induction `i_B(τ)` and to the
normalized induction `ī_B(τ)` from the opposite parabolic. This module supplies the simplest
sufficient condition for the diagonal hypothesis: the factors have pairwise disjoint weak
cuspidal supports. It is the situation of Proposition 7.4 of the source for a cuspidal
representation `ρ` and a representation whose weak cuspidal support does not contain the class
of `ρ`.

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`; the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`; `D s` gives it the topology of a
local split extension, and `ε` is a faithful character of `rootsOfUnity n F`. A family `π`
of a block shape `B` of `r` assigns to each block `i` a genuine smooth representation of the
cover of `GL_{B.size i}(F)`.

## Declarations

- `KPWeakCuspidalSupportsDisjoint B π`: for distinct blocks `i ≠ j` and multisets `S`, `T`
  such that `S` is a weak cuspidal support of `π i` and `T` one of `π j`
  (`IsKPWeakCuspidalSupport`), no class `x ∈ S` lies in `T`.
- `IsKPSupportMatrix.eq_zero_of_disjoint`: if `P` is a support matrix of `π` and the weak
  cuspidal supports of `π` are pairwise disjoint, then `P i j = 0` for all `i ≠ j`.
- `KPJacquetInductionSupportCriterionFor hn hA K H c D ε`: the body of
  `KPJacquetInductionSupportCriterionStatement` for one family of cocycles `K s`, one choice
  of splitting data `D` and one faithful character `ε`. For every nonempty block shape `B`,
  every family `π` of irreducible representations and every metaplectic tensor product `τ`
  of `π` for a character `ω` (with comparison data `m`), if every support matrix of `π` is
  diagonal then `τ` has Jordan–Hölder multiplicity one in the normalized Jacquet module
  along the standard parabolic of `B`, applied respectively to `kpNormalizedInduction` of `τ`
  and to `kpOppositeNormalizedInduction` of `τ`.
- `kpJacquetInductionSupportCriterionFor`: `KPJacquetInductionSupportCriterionStatement`
  implies `KPJacquetInductionSupportCriterionFor` for the Kazhdan–Patterson cocycles
  `steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`, under the hypotheses of the statement
  (`hζ`, the Hilbert-symbol condition `hH` on `H`, `hc`, `ψ`, `hψ`).
- `KPJacquetInductionSupportCriterionFor.multiplicityOne_of_disjoint`: under
  `KPJacquetInductionSupportCriterionFor`, if the `π i` are irreducible with pairwise
  disjoint weak cuspidal supports and `τ` is a metaplectic tensor product of `π` along a
  nonempty `B`, then `τ` has multiplicity one in the normalized Jacquet module along the
  standard parabolic of `B`, applied respectively to the standard and to the opposite
  normalized induction of `τ`.

## Proofs

- `IsKPSupportMatrix.eq_zero_of_disjoint`: let `x ∈ P i j`. Then `x` lies in the row sum
  `∑ j', P i j'`, a weak cuspidal support of `π i` (second clause of `IsKPSupportMatrix`),
  and in the column sum `∑ i', P i' j`, a weak cuspidal support of `π j` (first clause), by
  `Multiset.mem_sum`. Disjointness excludes this, so `P i j` has no member and is `0`
  (`Multiset.eq_zero_of_forall_notMem`). Only the row and column clauses of the support
  matrix are used.
- `kpJacquetInductionSupportCriterionFor`: the statement, applied to the given parameters,
  is the claim after unfolding the `let`-bound cocycles.
- `KPJacquetInductionSupportCriterionFor.multiplicityOne_of_disjoint`: apply the criterion;
  its diagonal hypothesis is `IsKPSupportMatrix.eq_zero_of_disjoint`.
