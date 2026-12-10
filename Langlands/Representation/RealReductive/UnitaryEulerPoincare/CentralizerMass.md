# Mass of a regular elliptic centralizer in `U(p, q)`

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.CentralizerMass` proves
that a Haar measure of trace-form density `c` on the centralizer in `U(p, q)` of a regular
elliptic point has total mass `c (2π)^n`, with `c > 0`. The trace density is
`ClozelRealPlace.HasTraceDensity` of `Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs`:
the mass of the exponential of a small box in the Lie algebra, divided by the volume of the box,
tends to `c` times the square root of the absolute Gram determinant of the trace form
`Re tr(XY)`.

## Results

- `pos_and_univ_of_hasTraceDensity`: at a regular torus point of the product unitary groups of
  `Langlands.Representation.RealReductive.UnitaryCartan`, a Haar measure with trace density `c` on
  the centralizer, for any Borel measurable structure on it, has `c > 0` and total mass
  `c (2π)^{|ι| n}`. The proof is that of `OrbitMeasures.pos_and_centralizer_univ_torusPoint`
  (`Langlands.Representation.RealReductive.UnitaryTorusMass`), repeated for an arbitrary Borel
  structure, since the measurable structures of the two settings differ.
- `hasTraceDensity_iff`: for the single factor `Unit`, the trace densities of
  `HarrisClozelRealPlaceInputs` and of `UnitaryTorusMass` agree.
- `hasTraceDensity_map_unitsConj`: conjugation by a unit preserves the trace form and commutes
  with the exponential, so it carries a measure of trace density `c` to one of density `c`.
- `eq_productUnitaryInvolution σ hσ`: an involution with `σ(X) = J X* J` is the one-factor
  signature involution of `UnitaryCartan`.
- `unitaryCentralizerLie_eq_skewCommutant` and `centralizer_conj`: the centralizer Lie algebras
  of the two settings agree, and conjugation transports Haar measures with trace density between
  centralizers without changing the total mass.
- `pos_and_univ_of_eq_torusPoint`, `isRegularPoint_of_isRegular`,
  `isEllipticPoint_of_isElliptic`, `vandermonde_ne_zero_of_isConj`: the comparison of regularity
  and ellipticity with the torus-point conditions of `UnitaryCartan`.
- `unitary_centralizer_mass_signature` and `unitary_centralizer_mass σ hσ γ hr he μ hμ`: for `γ`
  regular and elliptic in `U(p, q)` and a Haar measure `μ` on its centralizer with trace density
  `c`, `(μ univ).toReal = c (2π)^n` and `0 < c`.

## Proof of `unitary_centralizer_mass`

By `eq_productUnitaryInvolution`, `σ` is the signature involution. A regular elliptic `γ` is
conjugate in `U(p, q)` to a regular torus point (`exists_isConj_torusPoint`,
`Langlands.Representation.RealReductive.UnitaryCartan.WeylClasses`). Conjugation transports `μ` to
a Haar measure of the same density on the centralizer of the torus point, whose mass is given by
`pos_and_univ_of_hasTraceDensity`.

## Sources

The centralizer of a regular elliptic point of `U(p, q)` is a compact torus `U(1)^n`: Clozel,
*Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), printed pp. 124–125 (proof of Lemma 4.5). The normalization of the
mass by the trace form is the one of `OrbitMeasures` in `HarrisClozelRealPlaceInputs`; see the item
*The masses* of the derivation in the Markdown page of `UnitaryEulerPoincareAssociationStatement`.
