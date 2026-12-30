# Gluing stable tests on strong rows

For a source test $f$, `LocalMatching.CompactRows f` requires a compact
subset of the strong auxiliary rows representing all rows with nonzero
matching sum, up to translation by rational central kernel points and
geometric conjugation. The subset may also contain rows with zero sum.
This support condition is derived for the local transfer problem of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.2.4 (pp. 34–35) and I.4.11(i) (pp. 95–96).

In characteristic zero `transfer_strong` assumes `SliceVariation`,
`CompactRows f` and that every row with nonzero sum projects into the
interior of the strong norm locus. It gives a stable test supported over
the strong locus whose stable orbital sums equal the prescribed sums on
**all** strong rows. The support and variation hypotheses limit this
result to a part of the transfer problem.

* `agreement` is the set of strong rows where one test solves the
  equation. Covariance makes it saturated. Local constancy of stable
  orbital sums and of matching sums makes it clopen in the row space.
* `strong_at` uses the zero test at a zero sum. At a nonzero sum,
  invariance of strong regularity and transport of the zero equation
  show that the entire projected geometric class lies in the indicated
  interior. Localize a solution of the single equation there.
* `glue_strong` proceeds by finite induction starting with zero. For a
  new test, cut it to its agreement set and the previous solution to
  the complement, then add. This preserves the equations already solved,
  including all equations with zero sum, and solves the new ones.
* A finite subcover of the compact representatives by agreement sets
  suffices by saturation. Outside their union the desired sums vanish,
  so the induction also gives the equations there.
