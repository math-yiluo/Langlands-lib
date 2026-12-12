# The Iwasawa decomposition for a Borel pair with a reductive integral model

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedBorelIwasawaDecomposition`
and does not prove it.

## Statement

Let `M : RationalBorelModel k B` realize the Borel data `B` of the topological group `G` by a
Borel pair of a connected reductive group over the nonarchimedean local field `k` that extends
to a reductive integral model (see
[SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md)). The level `B.level` is
then the image of the integral points of the model, a hyperspecial maximal compact subgroup
\(K\), and `B.borel.P` is the group \(P\) of rational points of the Borel subgroup. The
proposition says that \(G=PK\): every \(g\in G\) is a product \(g=p\kappa\) with \(p\in P\) and
\(\kappa\in K\).

## Use

A vector \(f\) of the normalized principal series `B.principalSeries χ` satisfies
\(f(pg)=\delta_P^{1/2}\chi(p)f(g)\) for \(p\in P\), so under \(G=PK\) it is determined by its
values on \(K\). The module
[UnramifiedNormalizedIntertwinerReduction](UnramifiedNormalizedIntertwinerReduction.md) uses
this to show that a normalized self-intertwiner is determined by the limits that define it.

## Source

Casselman, *The unramified principal series of p-adic groups I. The spherical function*,
Compositio Math. 40 (1980), §1, printed p. 392, states the Iwasawa decomposition \(G=PK\) for
the minimal parabolic subgroup \(P\) and the special, good maximal compact subgroup \(K\)
introduced on p. 391, citing Bruhat–Tits, *Groupes réductifs sur un corps local*, 4.4.3. A
hyperspecial subgroup is special, and the Borel subgroup of a quasi-split group is a minimal
parabolic subgroup.
