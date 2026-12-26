# The rows of the unit identity, with and without rational matches

This module states two reformulations of the matching relation of
`Langlands.Endoscopy.Transfer.Spherical.UnitMatches`, the relation asserted by
the unramified unit identity of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.6.4 (p. 165), and Waldspurger, *L'endoscopie
tordue n'est pas si tordue*, §4.8. Both separate the rows of the matching
relation into those whose projected point has a rational match in the twisted
source and those whose projected point has none. The module states them and
does not prove them.

## Setting

`UnitMatches B U A` says that the auxiliary unit `A.unit` matches the source
test `U.test 1` (the characteristic function of the level, which has mass one)
for the factor `rawFactor B`. By the definition `Matches`/`MatchesWith` in the
module `Langlands.Endoscopy.Transfer.Matching`, this means:

* the measures are compatible, `N.CompatibleMeasures D S`;
* for every row `δ : N.rows E` (an upstairs regular point whose projection to
  the endoscopic group is strongly ambient-regular), a transversal
  `N.Representatives E δ` of the rational classes in the matching locus
  `N.locus E δ` exists, and for every such transversal `R` and every family `T`
  of representatives of the rational classes in the stable class upstairs,
  $$\mathrm{SO}_\delta(T,\ \texttt{A.unit})
  =\sum_{p\in R}\Delta(\delta,p)\,O_p(\texttt{U.test 1}),$$
  the right side being `transferSum D (rawFactor B) δ R (U.test 1)`.

The transfer sum has one term per rational class of matches, as in the
definition of transfer in MW I.2.4. On a row without matches it is an empty sum.

## `EmptyRowStatement`

If the matching locus `N.locus E δ` is empty, then a transversal exists (the
empty family) and every transfer sum on the row vanishes, for every coefficient
function `Δ` and every source test `f`.

## `UnitRowsStatement`

For all charts, factors `B : Factors N D S`, levels `U : SourceLevel D`,
`V : AuxiliaryLevel S` and actions `A : Actions V`, the relation
`UnitMatches B U A` holds if and only if

1. `N.CompatibleMeasures D S` holds, and
2. for every row `δ : N.rows E`:
   * if `N.locus E δ` is empty, the stable orbital integral
     `stableOrbitalIntegral S δ T A.unit` vanishes for every family `T` of
     stable representatives;
   * if `N.locus E δ` is nonempty, a transversal `N.Representatives E δ`
     exists, and the displayed transfer equation holds for every transversal
     `R` and every family `T`.

The first alternative is the vanishing of the stable orbital integrals of the
target unit at the points that do not come from the twisted source: the part of
the unit identity in which the source contributes nothing. Its proof in the
literature is part of the descent of Waldspurger, ch. 5; this module does not
prove it. The equivalence itself follows from the definitions and
`EmptyRowStatement`, with no input from harmonic analysis.
