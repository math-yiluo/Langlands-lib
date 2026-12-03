# Generic residue fields of the weak Chow cover

For chosen weak Chow data `D`, the cover `D.U` pulls back to `D.Q` over
the atlas `D.W`. The projection `D.q₂` is proper. Under the finiteness
and étaleness conditions on the chart and its fibre power in
`ChowData.finite_residueFieldMap_q₂`, each generic point of `D.Q` has a finite
residue field extension over its image in `D.W`.

The proof uses the reduced closure `D.Gbar` of the complete-tuples locus.
It pulls back the chart relation along the map from `D.Gbar` to the first
chart coordinate. The resulting scheme `E` maps to `D.Q` by base change of
`D.εU`. Étale openness of `D.q₁` and density of the image of `D.εU` give
dense range for `E → D.Q`. The composite `E → D.W` is locally quasi-finite
and quasi-compact. It is the composite of the base change of
`D.Gbar → D.W` with an étale chart relation projection.

The source `E` is Noetherian. There are finitely many closures of images
of its irreducible components, and their union contains the closure of
the image of `E`. Each of those closures is the closure of the image of
a component's generic point. A generic point of `D.Q` in the union is
therefore the image of one of these points. At such a lift, the field
extension along `E → D.W` is finite by quasi-finiteness. The field at
the intermediate point of `D.Q` embeds linearly into that finite extension.

This is a consequence of the dense chart-fibre-power construction in
`ChowCoverProof`. The Stacks Project's weak Chow proof uses the image of
a fibre power of the étale chart in a product of projective schemes.
The retained source `stacks-proper-scheme-covers-2026-11-11`
(SHA-256 `e292907b08ad26d3b6a61fe8f496c238acc18a4b8cfd5705c438873b4601f7f3`)
contains `089I.html`, Lemma 69.18.1.
[Stacks Project, Lemma 69.18.1 (089J)](https://stacks.math.columbia.edu/tag/089J)
