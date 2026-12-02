# Artin comparison for finite locally constant coefficients

`Langlands.Cohomology.ArtinComparison.ArtinCohomologyComparisonStatement`
is the global Artin comparison on the Library's two sites. Let \(X\)
be smooth and of finite type over \(\mathbf C\), expressed by smoothness
and quasi-compactness of its structure map. Let \(R\) be a commutative
coefficient ring.

In degree \(i\) the statement asserts an isomorphism of functors on
the full category of finite locally constant étale \(R\)-module
sheaves,
\[
H^i(X_{\mathrm{et}},-)\ \simeq\
H^i\bigl(X(\mathbf C),\varepsilon^*(-)\bigr).
\]
The two functors are `EtaleDerivedSections.cohomology` and
`TopologicalDerivedSections.ordinaryCohomology`, with the latter
preceded by the classical inverse image `ArtinComparison.inverseImage`.
Naturality in the coefficient sheaf includes the maps in a torsion
reduction diagram.

## Sources

M. Artin, SGA 4, Tome 3, Exposé XI, §4.0, identifies sheaves on local
homeomorphisms with sheaves on the ordinary opens and gives the
comparison morphism of sites. Théorème 4.4(iii), printed pp. 74–75
(one-based PDF pp. 77–78), gives the canonical cohomology comparison
for locally constant constructible torsion coefficients on a
smooth complex scheme. Exposé XVI, Théorème 4.1(ii), printed
pp. 232–233 (PDF pp. 235–236), gives the more general relative
constructible comparison. The registered source is
`sga4-1973-tome3-deligne-xvii-original-scan`.

The finite local values in the Lean statement have torsion underlying
abelian groups. The canonical maps in the source are \(R\)-linear for
sheaves of \(R\)-modules, by naturality with respect to the coefficient
endomorphisms \(r\cdot\mathrm{id}\). For the smooth proof, see also
J. S. Milne, *Étale Cohomology* (1980), III §3, Theorem 3.12 and
Lemma 3.15, printed pp. 117–118 (PDF pp. 131–132), registered source
`milne-1980-etale-cohomology`.
