# A local volume from one test set

`LeviPlaceSampleStatement` is a derived calculation for Arthur,
*A stable trace formula I. General expansions*, §1, pp. 16–22, (1.4),
(1.6) and (1.7). It assumes `HaarOrbitProductStatement`,
`ParabolicMeasureProductStatement`, `LeviPlaceVolumeStatement`,
`LeviRadicalScalesStatement`, `LeviPlaceModulusStatement` and
`UnipotentRadicalCellsStatement` for the entire result.

Fix a `PlaceIntegral` $D$ for a Levi induction, Haar families $P,Q$
on the two sides and a source component $i$. Given local points $x,y$
on the corresponding components at a place $s$, `D.Sample P Q i s x y t`
requires the following witnesses.

* Choose local quotient measures $l,k$ at $x,y$ satisfying `LocalAt`
  for $P,Q$ respectively, identifying the two sets of places.
* Choose a topological automorphism $a$ of the local radical inducing
  conjugation by $y$ through its inclusion in the ambient component.
* Write $\nu$ for the orbital image of $k$ and $\omega$ for the local
  parabolic image of the orbital measure of $l$ using $D$. Choose a
  measurable set $E$ with $0<\nu(E)<\infty$ and a finite nonnegative
  $c$ such that $\omega(E)=c\nu(E)$. Require
  $t=\sqrt{\Delta_s(a)}\,c$, with $\Delta_s$ the Haar character.

`D.Samples` imposes this test at each place on the coordinates of a lift
in the source height group and of its image. Suppose these two points are
strongly regular at each place. Give them quotient measures satisfying
`At` for $P,Q$ and suppose their induced volume is $q$. Then there is a
unique family $f$ of sample values. Each $f_s$ is positive and
$q=\prod_s f_s$. This statement concerns lifts for which the induced
volume exists. It does not require a local formula for the Jacobian.
