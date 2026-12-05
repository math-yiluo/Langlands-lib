# The Moy–Prasad isomorphism for a torus centralizer

`minimalCongruentCentralizerTorusIsomorphism` proves
`MinimalCongruentCentralizerTorusIsomorphismStatement` at an arbitrary
universe. Let \(P\) be a parahoric building datum of an affine group \(G\)
over a nonarchimedean local field \(F\), and suppose its maximal split torus
has centralizer \(Z\) that is a torus. For every proof of
`CentralizerModelStatement`, let \(\mathfrak z_r\) be the Lie lattice of
the chosen centralizer model at depth \(r\). If \(0<r\le s\) and
`MoyPrasadAlternative F G r s` holds, there is a surjective homomorphism
from the minimal congruent subgroup \(Z(F)_r\) onto
\(\mathfrak z_r/\mathfrak z_s\) with kernel \(Z(F)_s\).
`HasMoyPrasadQuotientIso` uses the intersections of the deeper terms with
the shallower terms. Here the two filtrations decrease with depth, so
the intersections are the terms at depth \(s\).
[Statement](KPMinimalCongruentCentralizerTorusStatement.md)

The proof applies `minimalCongruentCentralizerTorusIsomorphism_of_base`
with `IntegralModel.lieLatticeDescent` and
`minimalCongruentBaseMoyPrasad`. The reduction identifies \(Z(F)_r\) with
the inverse image of the depth-\(r\) minimal congruent subgroup of
\(Z_{F^{\mathrm{ur}}}\). The smooth centralizer model over the integers of
\(F^{\mathrm{ur}}\) has these integral points, which determine its Lie
lattice there. Lie-lattice descent identifies \(\mathfrak z_r\) with the
inverse image of that lattice in \(\operatorname{Lie}(Z)\). The reduction
uses these identifications at \(r\) and \(s\) to transfer the base-field
torus isomorphism to the centralizer groups and lattices. Under the first
alternative it transports weak inducedness to \(Z_{F^{\mathrm{ur}}}\) by
conjugacy of maximally split maximal tori. The other two alternatives
involve only the depths.
[Centralizer reduction](KPMinimalCongruentCentralizerTorus.md),
[Lie-lattice descent](../../GroupScheme/IntegralModel/LieLatticeDescent.md),
[Base-field torus theorem](TorusFiltration/BaseMoyPrasadProof.md)

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*
  (2023), §9.8, printed pp. 374–375 (PDF pp. 405–406), §13.3.3, printed
  pp. 470–471 (PDF pp. 501–502), and Theorem 13.5.1 (1) with its proof,
  printed pp. 474–476 (PDF pp. 505–507).
  `kaletha-prasad-2023-bruhat-tits-new-approach`,
  SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
- Kaletha and Prasad, *Corrections and additions*, version of 1 November
  2024, p. 50, Definition B.10.8 (4) and Remark B.10.15 for the base-field
  definition of the torus filtration and descent of its smooth model.
  `kaletha-prasad-2024-corrections`,
  SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
