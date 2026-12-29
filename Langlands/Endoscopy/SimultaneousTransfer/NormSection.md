# A distinguished rational match on the target slice

For the matching rows of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.2.4, pp. 34–35, this module
constructs a continuous choice of rational match near a given match,
along the auxiliary centralizer slice. This is an internal local
construction for the nonarchimedean setting of I.4.11(i), pp. 95–96.

Work over a characteristic-zero nonarchimedean local field with a
`LocalMatching`. Fix an auxiliary regular point \(\delta\), a regular
source point \(p\), and a [NormLift](NormLift.md) \(L\) at this pair.
Such a lift exists whenever \(p\) belongs to the matching locus of
\(\delta\). Denote projection by \(\pi\) and the partial homeomorphism
of neutral centralizers by \(e\).

`NormLift.domain` consists of strong rows \(d\) for which
\(\pi(d)\pi(\delta)^{-1}\) is the underlying point of some \(v_d\)
in the target of \(e\). This contains all sufficiently nearby strong
rows on the slice \(d\delta^{-1}\in Z_\delta(F)\), with the full
twisted centralizer upstairs. Indeed, `project_mem` from
[StableIntegrand](StableIntegrand.md) puts this projected difference
in the neutral subgroup downstairs. The target of \(e\) is relatively
open there and contains the identity, so continuity of projection
gives the required neighborhood.

On that domain `sectionPoint` is \(P(d)=e^{-1}(v_d)p\), with the
inverse taken in the sense of the partial homeomorphism. Off the
domain it takes the value \(p\). At the central row the coordinate is
one and hence \(P(\delta)=p\). For any two rows in the domain,
`NormLift.translate` supplies common conjugators for the projected
rows and their chosen sources. Applying this with both rows equal
gives the norm relation. Strongness of the row and
`model_of_strong_related` give a regular model for the chosen source.

`continuous_section` proves continuity along every continuous family
of regular target points in the domain by composing the projected
difference with the continuous local inverse and multiplying by \(p\).
The multipliers are in the neutral centralizer of \(p\). Consequently
the full centralizers of the distinguished points coincide with that
of \(p\) by `Same.rational`, and all pairwise differences belong to
this common subgroup. Finally `enumeration` applies
[NormBranch](NormBranch.md) at any parameter to enumerate every rational
class along a family in the domain.
