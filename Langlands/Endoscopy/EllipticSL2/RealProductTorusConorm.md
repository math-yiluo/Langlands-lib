# Fixed translates with independent torus combinations

`TorusConorms` applies the ordinary product formulas of
`RealProductTorusMatching` to the unaveraged integrals in
`OrbitalAverage.MatchesTranslates`. It concerns one fixed group test $f$
and one fixed endoscopic function $g$. For each positive twisted central
element $l$, choose a finite combination $P(l)$ of group products and a
finite combination $Q(l)$ of torus products. The real places, local
nonsquare radicands, finite coordinates, regular transfer parameters,
group Haar measures, torus measures and central Jordan measures are fixed.

For every linked admissible triple and endoscopic point, and every choice
of the endoscopic orbital data, the following are hypotheses.

* One regular coefficient vector $b$ and two arrays of finite point masses
  $p,c$ work at **all** $l$. They may depend on the triple, point and
  orbital data. The arrays satisfy `CalibratedOrbits`, including the
  collection over the fibres of $\pi$ and the signed factors divided by
  the individual Jordan measure scales.
* The actual group orbital integral on `translate l f` is the sum of
  `sourceExpansion` against $P(l)$.
* The actual endoscopic orbital integral on `shift B D (m.n l) g` is
  the sum of `torusExpansion` against $Q(l)$.

These assumptions include singular conorms. There is no assertion of
existence of the decompositions or of the fixed tests.

For the special decompositions `QuadraticConorms`, which evaluate the
target on the transferred products themselves, `QuadraticConorms.direct`
applies `sourceExpansion_eq_transferred` in each sum. This proves
`MatchesTranslates` without using auxiliary characters, rational central
lifts, distinct central tuples, or a condition on $W$.

For the independent combinations, suppose the real index set is nonempty,
the global radicand is nonsquare and $W$ is open.
`TorusConorms.iff_quadraticConorms` uses regular row agreement at each $l$
to substitute one torus expression for the other, keeping all coefficients.
Consequently `matchesTranslates` gives equality of the unaveraged integrals
throughout the fixed family. `averagedMatching` invokes
`OrbitalAverage.averaged`, retaining its inputs for split centres, measures
and orbital integrals, connected reductivity, quasi-semisimplicity, split
regularity, elliptic measures and test hypotheses on $f,g$. The resulting
averaged identity uses the measure ratio of that theorem.

There is also a criterion starting with agreement at the identity.
`conormSums` pushes $P(l)$ forward by `torusPair` and uses
`torusExpansion_interpolates` to supply a common interpolable functional
without any agreement hypothesis. In `matchesTranslates_of_move`, both
row functions arise from their identity values by the same prescribed
map for each $l$, with a relative character on the torus side. If the
group is connected reductive and the character has a common nonzero
exponent, `AlignedSums.of_move` and
`ConormSums.matchesTranslates_of_exponent` give the desired equality.
The latter result uses existence of roots in the positive centre to
eliminate the character. The transformation laws are essential hypotheses
of this argument.
