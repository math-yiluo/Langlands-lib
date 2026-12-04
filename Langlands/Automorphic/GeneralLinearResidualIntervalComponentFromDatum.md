# Interval components of the residual spectrum from the cuspidal data

The module `Langlands.Automorphic.GeneralLinearResidualIntervalComponentFromDatum` works in the
namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. It proves that detection by cuspidal
data and the interval components of one datum together give an interval component of every
noncuspidal irreducible summand of canonical `L²([GL_{r+1}])`.

## Results

- `sum_intervalLengths_eq_of_equiv m e`: for `m : Fin l → ℕ` and a bijection
  `e : (Σ i, Fin (m i)) ≃ Fin k`, the interval lengths add up to the number of blocks,
  `∑ i, m i = k`. The proof compares the cardinalities of the two finite types.
- `generalLinearResidualIntervalComponent_of_cuspidalDatum`: the statements
  `GeneralLinearCuspidalDatumDetectionStatement`
  (`Langlands.Automorphic.GeneralLinearCuspidalDatumDetectionStatement`) and
  `GeneralLinearCuspidalDatumIntervalComponentStatement`
  (`Langlands.Automorphic.GeneralLinearCuspidalDatumIntervalComponentStatement`) imply
  `GeneralLinearResidualIntervalComponentStatement`
  (`Langlands.Automorphic.GeneralLinearResidualIntervalComponentStatement`).

## Proof

Let `P` be an irreducible closed invariant subspace of canonical `L²([GL_{r+1}])` that is not
contained in the cuspidal subspace `canonicalFullAEL2CuspidalSubmodule`. Choose `y ∈ P` outside
the cuspidal subspace (`IsConcreteLE.not_le_iff_exists`).

1. **A datum detects `y`.** Suppose `y` were orthogonal to the packet space of every datum with
   `k > 1` blocks whose realizations are trivial on the positive split centres of their blocks.
   Then the detection statement puts `y` in the cuspidal subspace, a contradiction. So there are
   such a datum `(k, d, hd, S)` and a vector `v` of its packet space with `⟪v, y⟫ ≠ 0`.
2. **Its interval component.** The interval component statement for this datum and `y` gives a
   grouping `(l, m, c, e)` of the `k` blocks into intervals, presentations `Q i` of the labels
   `S (c i)`, a Haar measure `dz` on the interval centre space and a continuous linear map `B`
   with `B y ≠ 0`, an invariant kernel and the Hecke equations at all places outside the
   exceptional sets of the `Q i`.
3. **The component of `P`.** The witnesses of `GeneralLinearResidualIntervalComponentStatement`
   are `l` intervals with lengths `m`, sizes `d (c i) + 1`, realizations `S (c i)`, the
   presentations `Q`, the measure `dz` and the map `B`. The remaining conditions are checked as
   follows.
   - `∑ i, m i = k` by `sum_intervalLengths_eq_of_equiv`. Since `k > 1`, this gives
     `1 < ∑ i, m i`, and it excludes `l = 0`, so `0 < l`.
   - Each `m i` is positive because the interval `i` contains the position of its labelling
     block `c i`, some `u < m i`.
   - The realizations `S (c i)` are trivial on the positive split centre by the choice of the
     datum.
   - `y ∈ P` and `B y ≠ 0`. The invariance of the kernel of `B` on all of `L²` gives it on `P`.
   - At an unramified place the interval Satake parameters are those of the datum statement.
     Its Hecke equations hold for every spherical eigenvector of `L²`, in particular for those
     in `P`.

The proof of the main theorem runs with a raised heartbeat limit
(`set_option maxHeartbeats 1000000`), because of the size of the elaborated statements.

## Relation to the literature

Step 1 is the decomposition of `L²` along cuspidal data (Arthur, *Eisenstein series and the trace
formula*, Lemma 6, p. 257; quoted by Mœglin–Waldspurger, Introduction, p. 605). Step 2 is
Mœglin–Waldspurger §II.3, pp. 647–649. The Markdown pages of the two statement modules give the
sources and the derivations; this module proves only the combination.
