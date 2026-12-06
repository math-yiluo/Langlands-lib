# Kazhdan–Patterson Lemma II.1.1

`kpAdelicTorusMaximalAbelian` proves
`Langlands.KazhdanPatterson.KPAdelicTorusMaximalAbelianStatement` for both
Hilbert symbol conventions. It identifies the centralizer of the indicated
subgroup \(S\) inside the preimage of the diagonal torus with \(S\) itself.

The rational splitting projects to the rational diagonal. Under the idèle
equivalence its diagonal entries are principal idèles. The equivalence also
preserves the scalar and power conditions of `kpPowerCenterImage`. Thus the
projection of \(S\) is the diagonal image of `kpIdelicTorusSubgroup`. The
projection is surjective, and \(S\) contains its kernel through
`kpPowerCenterPreimage`. Consequently \(S\) is the full preimage of this
diagonal image.

The commutator criterion in `KPAdelicTorusCommutator` reduces centralizing
\(S\) to annihilating the projected tuples under the idelic torus pairing.
The annihilator equality in `KPIdelicTorusIsotropy` identifies those tuples
with `kpIdelicTorusSubgroup`. It follows both that all elements of \(S\)
commute and that every diagonal lift commuting with \(S\) belongs to \(S\).

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), Lemma II.1.1, p. 107, and Proposition 0.3.1, pp. 55–56.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
