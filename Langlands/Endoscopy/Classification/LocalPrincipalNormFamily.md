# Central deformation of rational matching rows

`PrincipalCuts.NormFamilyStatement` is a criterion for `Deforms` in the
chamber argument of `LocalPrincipalIncidence`. It concerns the saturation
of the rows of a single `Rational.MatchingData` in the two orbit charts.
Fix central homomorphisms $z,w$ from $F^\times$, a base parameter $t$,
and a `CentralParameter` $A$. The two hypotheses separate the geometric
and transfer-factor calculations.

* `MeasuredMotion` concerns rows whose two lists lie in the images of
  the given Levi subsets. Each orbit is adapted to its descent chart.
  For $a$ near $1$ off the zeros of a nonzero polynomial, there is another
  row in the saturation, again with adapted orbits, and bijections of
  the two lists satisfying `Descent.Along` for $z(a/t)$ and $w(a/t)$.
  This includes calibration of the centralizer measures on a compact set
  and the ratio involving discriminants, half moduli and Jacobians.
* `CentralParameter.OnChambers` concerns individual rational matches.
  For a match with source point $x$ and a representative $y$ of the
  indicated geometric target class in these chambers, choose a common
  root line displaying the original root product at $1$. When $b$ is
  regular for this line and the two translates belong to a new match
  and its geometric target class, the new product must be displayed by
  the same line at $b$. For the cycle of the ordered pair (new, old),
  the maps in `CentralParameter.Restricts` must be adjoint, give the
  geometric representative up to a boundary and restrict the dual
  representative to the specified Weil parameter.

The conclusion is `Deforms` at $z(t),w(t)$ with scalar $A.\mathrm{value}(t)$,
the inverse pairing. The criterion comes from combining the rational
representatives of `NormRowsStatement` with the finite avoidance of
`RootRegularStatement`, the root restriction in `AdaptedNormStatement`
and the common character in `FactorLineStatement`. The target list is
nonempty, so a target representative can be fixed even when the source
list is empty. The criterion leaves both geometric hypotheses to be
verified for the chosen matching datum.
