# The Speh datum from an interval spectral component

The module `Langlands.Automorphic.GeneralLinearResidualIntervalComponentReduction` proves
`generalLinearResidualSpehDatum_of_intervalComponent`:

```
GeneralLinearResidualIntervalComponentStatement → GeneralLinearResidualSpehDatumStatement
```

It also proves `intervalEigenvalues_zero_coe_of_single`. With one interval, the translated
interval multiset at the zero centre is the multiset of the interval's base parameters. The phase
`|det|^{i s}` is one at `s = 0`, and the sigma type over `Fin 1` is reindexed by
`Equiv.uniqueSigma`.

## Proof

Fix `P`, a form realization `(Q, j)` of `P` and a finite induced constituent datum `T₀` of `Q`, as
in `GeneralLinearResidualSpehDatumStatement`. The component statement supplies interval data
`(m, d, S, Q')`, a Haar measure on the interval centre space and the component `B`.

1. `IsCanonicalL2SummandRealization.eventually_hasStandardHeckeEigenvector` gives, at almost every
   finite place `v`, a nonzero vector `x` of `P` fixed by `GL_{r+1}(𝒪_v)`. The standard spherical
   Hecke operators act on `x` by the standard scalars of `α`, the sum of the spectra of the blocks
   of `T₀` at `v`.
2. At such a place outside the exceptional sets of the `Q' i`, the component statement transfers
   the eigenvalue equations of `x` to `B x`. `intervalSpectralComponent_eq_one_of_hecke` then shows
   that there is one interval, and that the interval multiset at the zero centre is `α`. The
   kernel of `B` in the irreducible `P` is closed and invariant, so it is zero, and `B x ≠ 0`. The
   additive Haar measure makes positive-dimensional centre spaces carry no fixed Satake multiset.
   Applying this at one such place (finite places of a number field are infinite) gives `k = 1`.
   Then `1 < ∑ m i` becomes `1 < m 0`.
3. With one interval, the zero-centre multiset is the multiset of the base parameters, which by
   the component statement is the Speh multiset `∑_u q_v^{-((m+1)/2 − (u+1))} α(Q' 0, v)`. This
   expression is the sum of the spectra of the twisted presentations
   `(Q' 0).heckeDeterminantTwist (spehBlockCharacter F m u)`. So the summed Euler polynomials of
   `T₀` and of the `m` twists of `S 0` agree at almost every place.
4. Jacquet–Shalika's rigidity theorem (`Automorphic.Unramified.cuspidalSpectralRigidity`) then
   matches the cuspidal classes of `T₀` with the twists `S 0 ⊗ |det|^{(m+1)/2 − (u+1)}`,
   `u < m`, with multiplicity. This is the conclusion of `GeneralLinearResidualSpehDatumStatement`,
   with `1 < m` and `S 0` trivial on the positive split centre.

Steps 3 and 4 follow the comparison in `generalLinearResidualSpehDatumFromHeckeData`. Here the
interval component replaces the global spherical Hecke character.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. 22
  (1989), 605–674 (`moeglin-waldspurger-1989-residual-spectrum`). Théorème, p. 606 (PDF p. 3),
  and §II.3, pp. 647–649 (PDF pp. 44–46).
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic forms
  II*, Amer. J. Math. 103 (1981) (`jacquet-shalika-1981-euler-ii`), Theorem (4.4), p. 809.
