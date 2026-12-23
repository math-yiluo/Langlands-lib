# Changes of real auxiliary data with Haar lines

`RealStable.Identification` applies the auxiliary identifications of
Mœglin–Waldspurger, vol. 1, I.2.5, pp. 38–39, to the real stable
spaces of [KDiagram](KDiagram.md). It comprises a smooth gluing
datum, a covering by paired measured orbits and the character law on
the fibre product. [Continuity and support transport](ArchAuxiliaryDual.md)
give the isomorphisms `tests` of stable quotients and `dual` of
continuous distributions over corresponding semisimple sets.

`measured` identifies the two tensor products with Haar lines using
the chosen reference measures downstairs. `pull` uses the dual Haar
lines in the opposite direction. Thus these identifications take
coordinates in one reference measure to coordinates in the other.
The theorem `pairing` expresses the adjunction of the two maps in
these coordinates.

For three systems assume that the base maps compose and the weights
satisfy $w_{13}(p,r)=w_{23}(q,r)w_{12}(p,q)$ on matching triples.
The direct identification agrees with the composite on measured
tests and the pullbacks compose in reverse order. If the base is
fixed and a weight is multiplied by $z\in\mathbb C^\times$, both the
test map and its pullback are multiplied by $z$. These assertions
follow first on representatives from the [pointwise gluing
formulas](ArchAuxiliary.md), then on the quotients by surjectivity,
and finally on supported distributions by evaluation.
