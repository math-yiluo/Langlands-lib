# Interval Satake parameters as sums of twisted block spectra

Let `k` intervals have lengths `m i` and block ranks `d i`. The interval parameter
`a i : Fin (m i * d i) → ℂˣ` is a list of nonzero complex numbers, `q` is a real number and `s` is
a point of the interval centre space `IntervalCentreSpace m d`. The module
`Langlands.Global.GeneralLinearResidualIntervalHeckeSpectrum` defines the translated interval
multiset `intervalEigenvalues m d hsize a q s` of rank `r + 1`. It multiplies every entry of `a i`
by `exp(-i (log q) s_i)`.

`intervalPhase m d q s i` is this unimodular factor of interval `i`, as a unit. When `q` is the
residue cardinality of a `p`-adic field, it is `q^{-i s_i}`, the value at a uniformizer of the
unramified character `|·|^{i s_i}`.

## Multiset identities

- `coe_intervalEigenvalues`. The multiset of `intervalEigenvalues m d hsize a q s` is the sum over
  the intervals `i` of the multiset of entries of `a i`, each multiplied by
  `intervalPhase m d q s i`.
- `coe_intervalEigenvalues_eq_sum_scale`. Suppose each interval parameter has the multiset
  `∑_{j < m i} b i j • E i`. Here `E i` is a spectrum of some rank `n i` and `b i j` are nonzero
  scalars; `c • E` multiplies every eigenvalue of `E` by `c` (`Eigenvalues.scale`). Then the
  translated multiset is
  `∑_i ∑_{j < m i} (intervalPhase m d q s i * b i j) • E i`.
- `coe_intervalEigenvalues_eq_sum_blocks` reindexes this sum by blocks. Let `e` be a bijection
  from the pairs `(i, j)`, `j < m i`, to `Fin l`. Let `sp β` be spectra with the multiset of
  `E i` at `β = e (i, j)`, and let `u (e (i, j)) = intervalPhase m d q s i * b i j`. Then the
  translated multiset is `∑_β u β • sp β`.

## Hecke scalars

`cornerAction_of_isSubquotientOf_eq_intervalEigenvalues` works over a `p`-adic field `F`. It
combines the reindexed identity with
`UnramifiedTwistHecke.cornerAction_of_isSubquotientOf_twistedProductInduced_of_hasSphericalSpectrum`.

The setting is as follows.

- The blocks `β` of a block shape of `r + 1` have sizes `nb β + 1`.
- Each `σ β` is an actual irreducible admissible representation of `GL_{nb β + 1}(F)`. Its
  spherical spectrum `sp β` has the multiset of `E i` at `β = e (i, j)`.
- Block `β` is twisted by the unramified character of the determinant whose value at a
  uniformizer is `u β`, where `u (e (i, j)) = intervalPhase m d q s i * b i j`.
- `π` is a smooth subquotient of the normalized induction of the twisted blocks.

Then every standard double-coset operator acts on the `GL_{r+1}(O_F)`-fixed vectors of `π` by
the standard Hecke scalar of `intervalEigenvalues m d hsize a q s`.

The hypotheses fix no relation between `q` and `F`. The theorem uses only the multiset identity.

## Origin

In Mœglin–Waldspurger §II.3, the operator `A_p` takes values in the induced representation
`I(J_p, z)`. This representation is induced from the local Speh blocks of the intervals, each
twisted by `|det|^{z_i}`. Its spherical constituents therefore have the Satake parameters of
the translated intervals. This module records the bookkeeping that identifies those parameters
with the multiset `intervalEigenvalues`, in the form used by the Hecke equations of the interval
spectral components. The identification of the representations themselves is not part of this
module.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. 22
(1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.

- §II.3, printed p. 647 (PDF p. 44): the image of `N(w_p, s)` is `I(J_p, z(s))`.
- §II.3, printed p. 648 (PDF p. 45): the definition of `A_p φ`, with values in that induced
  representation.
