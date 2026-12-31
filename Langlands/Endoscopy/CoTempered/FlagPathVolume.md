# Compact masses along a flag path

For the normalized integral diagram of AGIKMS, Theorem 6.5.1, p. 114, this calculation relates a measure on the initial Levi pair to the Weyl quotient of an individual arrow. The scale is a specified compact orbit mass \(m\).

`pairVolume` puts `flagVolume` on the same-Levi quotient by the identity on representatives. `arrowVolume` uses the chart of the standard integral. `firstVolume` identifies these measures after applying the quotient map of the first lift.

For a later lift \(c\) following the partial product \(a\), pull the two radicals back by \(a\). `coveredAlong` transfers the covering by compact open subgroups through the two restricted conjugation isomorphisms. When the representative of \(a\) belongs to \(K\), conjugation by it preserves \(K\). Hence `map_flagVolume` preserves the chosen normalization. The square of the ordinary quotient chart, the two identity charts and the Weyl translation commutes on every representative. This proves `laterVolume` for the full map `stepWeyl`, with no additional factor. Identifying the mass prescribed by a given choice of self-dual measures is a separate calculation.
