# Finite-place cuspidal data from a one-point interval contribution

The module `Langlands.Automorphic.GeneralLinearResidualIntervalDatumStatement` states
two propositions in the namespace `Langlands.Automorphic.DiscreteHeckeIsolation`.

## `GeneralLinearResidualIntervalDatumStatement`

Let `P` be a noncuspidal irreducible closed invariant subspace of canonical
`L²([GL_{r+1}])` over a number field in `Type` with compact additive adele quotient.
For each form realization `(Q, j)` of `P`, this proposition supplies a finite-place
cuspidal datum of `Q`. The datum uses `IsFiniteInducedConstituent`, with presentations
of universe `.{0, 0}` whose finite local components are irreducible and admissible.

The datum's `k` block indices are assigned by an equivalence
`Fin k ≃ Σ i : Fin l, Fin (m i)` to the positions in `l` nonempty intervals,
where `l > 0`. On each interval `i`, a normalized cusp `S i` of `GL_{d i + 1}`
is trivial on the positive split centre. A parameter `s` lies in the single-point
slice `IntervalParameterSlice m (fun i => d i + 1)`. At a position `(i, j)` the
block class is the class of `S i` twisted by the determinant norm to the
complex exponent `s.val i j`.

Mœglin–Waldspurger define the intervals and their parameters in §II.2.
In §II.3 the local representation contributed by each interval is the image of
the normalized intertwining operator on the product of those twists. The discrete
part comes from the contributions for which the space `Z(p)` is a point.
`IntervalParameterSlice` represents the same parameter space before subtracting
the real parts of the exponents and recording the interval centres. The local
quotients provide the finite-place constituent data of the automorphic model,
using the local components from tensor factorization. The twist of each
normalized cusp is recorded as a cuspidal class, with the original datum's
order represented by the equivalence.

## `GeneralLinearResidualIntervalDatumReductionStatement`

This proposition says that `GeneralLinearResidualIntervalDatumStatement` implies
`GeneralLinearResidualSpehDatumExistenceStatement`. The one-point condition forces
one interval and its exponents are the centred Speh exponents. To obtain length
greater than one, the reduction uses the cuspidal exclusion of `P`. The
cuspidal-support existence result for operator subquotients with zero image of
cuspidal forms gives a datum with at least two blocks. By finite-place uniqueness,
the datum from the one-point contribution has the same number of blocks.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm.
  Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`. Section I.11,
  p. 640 (PDF p. 37), and §§II.2–II.3, pp. 645–649 (PDF pp. 42–46).
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer,
  2024. `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
  Theorem 6.6.2, pp. 170–171 (PDF pp. 184–185), Corollary 10.7.3, p. 287 (PDF p. 299),
  and Theorem 10.8.1 and (10.36), pp. 289–290 (PDF pp. 301–302).
- D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 179–183. `flath-1979-tensor-products`, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`. Theorem 4, p. 182
  (PDF p. 178).
