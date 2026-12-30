# An elliptic Levi chart at a prescribed rational point

`TraceCriterion.ellipticLevi` proves `TraceCriterion.EllipticLevi` from
`TemperedTraceInputs`. Let \(X\) be a measured twisted source over a
nonarchimedean local field of characteristic zero. Write \(G\) for its group,
\(\alpha\) for the twist and \(\omega\) for its admissible character. Given a
strongly regular rational point \(p\) whose full rational stabilizer lies in
\(\ker\omega\), the proof constructs a measured Levi in which the identity
represents \(p\) and is elliptic. The argument works also for an already
elliptic point, so the nonellipticity hypothesis is unused.

## The split torus and the origin

The construction follows the split centralizer description of ellipticity
in Waldspurger, *La formule des traces locale tordue*, §4.1, p. 102
(arXiv:1205.1100v2). In `existsLeviAt`, take a regular model with full fixed
group \(Z\) for \(\operatorname{Ad}(p)\alpha\). Strong regularity gives
commutativity of \(Z\). Take its largest central split torus \(S\) and a
cocharacter \(\chi\) of \(S\) whose centralizer in \(G\) equals the
centralizer of \(S\). The dynamic parabolic of \(\chi\) and its Levi
\(M=Z_G(S)\) form a rational parabolic pair. The twisted adjoint action at
\(p\) fixes \(\chi\), so it preserves the pair. The origin criterion gives
an origin with value \(p\) and a restricted twist \(\beta\) on \(M\).

A cocharacter of \(M\) fixed by \(\beta\) maps into \(Z\) by the two
restriction identities of the origin. It is central there by commutativity,
so it factors through \(S\) by the universal property of the largest central
split torus. Since \(M\) centralizes \(S\), this cocharacter is central in
\(M\). This proves `EllipticAt` at the identity.

## Rational coordinates and integration

`exists_presentation` takes the represented unipotent radical \(U\) in the
Levi decomposition. For each \(m\in M(F)\), the twisted adjoint action at
\(j(m)=i(m)p\) fixes \(\chi\), since \(i(m)\) centralizes it. The dynamic
unipotent functor therefore gives an automorphism of \(U\) with the required
commuting square. `rationalIwasawaCompactExistence` supplies a compact open
subgroup \(K\) for a minimal parabolic. The passage to the dynamic parabolic
of \(\chi\), followed by the Levi decomposition on rational points, gives
\(G(F)=i(M(F))U(F)K\), identifying the radical with its image.

`Presentation.chart` adapts the rational-point arguments of
`TraceFormula.Local.ConstantTerm.ArchChart`. The multiplication isomorphism
and its two inverse components give a homeomorphism onto the parabolic
points. The parabolic inclusion is a closed embedding. In the twisted
product map, first apply the radical automorphism at the origin, then use
ordinary multiplication and translate on the right by \(p\). This proves the
second closed embedding. The commuting squares give stability of the radical,
normalization by the Levi and compatibility with both twisted actions.

For the positive continuous modulus \(d\), `modulus_local` uses the identity
\(d(my)=d(y)c(m)\), where \(c(m)\) is the Haar scaling character of Levi
conjugation on the radical. Choose a compact open subgroup of \(M(F)\) and
let \(a\) maximize \(d\) there. For \(m\) in that subgroup, the bounds at
\(ma\) and \(m^{-1}a\) imply \(c(m)\le 1\) and \(c(m)\ge 1\), respectively.
The modulus is therefore constant on each right coset. `coordinates` uses
`exists_productHaar` for the given ambient measure and a Haar measure on
\(M(F)\). `LeviChart.parabolicChart` supplies the square root of the modulus.
Associativity identifies the resulting integration formula with the one in
`SourceRestriction`. The restricted twist has finite geometric outer order by
`MW.LeviSpace.outerOrder`.

## Orbital measures and the character

`chooseNeutral` chooses the measure for each strongly regular Levi point.
On the common regular locus, `IntermediateSource.neutralEquiv` identifies
the neutral rational stabilizers by \(i\). Transport the ambient Haar measure
by the inverse equivalence. Mapping it forward recovers the given measure.
At all other regular Levi points, closedness gives a locally compact neutral
stabilizer and one can choose any Haar measure.

`measured` uses right invariance of Levi Haar measure and
`OrbitalMeasures.ofHaar` to obtain both orbital measures with counting measure
on the finite intermediate quotient. Convergence follows from
`semisimpleOrbitProper` and `weightedIntegrable`. The character is
\(\omega\circ i\), and `SourceChartNormalization.trivialOnRadical` gives
triviality of \(\omega\) on the radical by contraction. These facts give the
full measure and character restriction at all required points.

Finally \(j(1)=p\). `leviSemisimpleDescent` and `regular_of_ambient` give
regularity at \(1\), hence a common regular row with ambient point \(p\).
The restricted character has norm one. Every \(\beta\)-fixed central point
fixes \(1\) under twisted conjugation, so `j_conj` sends it into the full
rational stabilizer of \(p\). The kernel hypothesis therefore gives the
remaining admissibility condition.
