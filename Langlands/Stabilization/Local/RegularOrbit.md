# From regular rows to one proper Levi orbit

`RegularOrbit.Statement` is the proper Levi calculation for the geometric
lemma of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.2, pp. 1228–1229. It returns from (2) to the sums with coefficients
$A^{\tilde L}(\mathcal O_{\tilde L},V,\omega)$ and computes the scalar at
the selected Levi. It works with one representative and uses the same value
on its whole Weyl orbit.

## Coefficients and support

`Levi` uses `Descent.GeometricCoefficients.System` at the chosen finite places
and all infinite places. `I` and `IE` supply the two weighted forms at the
fixed ambient test. On a stable class $O$ the ordinary value is `I` on
`Input.invariant O`, the sum over local rational classes from VI.5.1. The
endoscopic value is `IE` on `System.AE`, the transferred coefficient of
VI.5.4. Their coefficient identity at this proper Levi is the induction input
`Proper.transfer`. This leaves the two weighted forms to be compared.

`Proper` also requires good levels, continuous separating invariants, rational
support of each nonzero coefficient with integrality outside the chosen
places, and a compact set meeting all stable classes contributing on the
ordinary side. Using `RationalSplittingStatement` and
`ClassFinitenessStatement` from the geometric descent theory, the ordinary
values have finite support. In the selected case finite support of the
endoscopic values is an input, as supplied by the rearrangement of VI.6.11.

## Hypotheses on the regular expansion

The finite maps, real links and test conditions are those of `MixedSplitting`.
`Rows` requires a span condition on the coefficient of each local rational
class, for every global point projecting to it that is integral outside the
chosen places. This is the
regular support and splitting input on p. 1229. It allows a linear combination
with arbitrary normalizations. A row annihilated by all forms being compared
can also occur. The hypotheses leave the geometric passage to regular rows
and the realization of the indicated evaluations explicit.

* `Removed` uses the rows of `MixedSplitting.Expansion.Removed`. They give
  equal ordinary and endoscopic class terms and hence equal orbit totals.
* `Selected` identifies the Levi group and twist. Each contributing row has
  the two full splitting expansions for the same rational regular point as
  in `MixedSplitting.Expansion.Selected`. A test coordinate $t$ is supplied
  whose value on that row realizes the mixed orbital evaluation of $h_V^f$.
  The comparison is required only on the indicated generators. This does
  not assert that every almost compact tensor is a compact test.

## The Weyl factor

For the selected Levi the difference at $O$ is
$-A^{\tilde M}(O,V,\omega)(t)$, with the epsilon convention of
`FiniteDescent`. These unweighted terms also have finite support. With
ambient Weyl group $W$, Levi Weyl group $H$ and stabilizer $N$ as in
`Descent.LeviWeylOrbit`, summing the common class sum over $W/N$ with
weight $|H|/|W|$ gives

$$
 X_{\mathrm{ord}}-X_{\mathrm{endo}}
   = -[N:H]^{-1}\sum_O A^{\tilde M}(O,V,\omega)(t).
$$

The nonzero scalar `FiniteDescent.scalar` incorporates the order of subtraction.
Identifying the unweighted sum with the whole geometric side on the Levi by
cuspidality, as at the end of p. 1229, is a separate step.
