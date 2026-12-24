# Change of Weyl group for the spectral integrals

In *A stable trace formula I*, §10, pp. 134–135, Arthur passes from (10.8)
to (10.9) by eliminating the Levis without correspondence and changing the
Weyl ratios on the surviving classes. Page 144 calls for this argument with
spectral integrals and Corollary 9.4. The results here give the integral
step, conditional on the orbit calculation and on local and global inputs.

For an inner Levi \(j\), `SpectralRows` equips its rows with measures and
`evaluate` forms the sum of integrals against the given coefficients with
their datum weights. In the spectral analogue of (10.9), the row values
are endoscopic weighted characters on stable labels. On the star side,
`LeviIntegrals.correspondence` integrates the two families \(I,S\) of a
`Geometric.LeviCorrespondence` against the same coefficients as the
extension value \(B\). Each integral becomes the value on one index with
coefficient one.

`Change` requires the label, weight, coefficient and value identities
of `LeviCorrespondence.Transport` together with measurable embeddings of
the index spaces preserving the measures. `Change.integral` applies the
change of variables to any pair of compatible value families, so it also
applies to the stable correction. `Weyl` records the two orbit labelings,
the comparison of relative Weyl groups, the individual ratios and the
changes on each common orbit. These induce `Weyl.classes` on integrated
values.

Suppose the inner row products are integrable and the endoscopic values
vanish on star Levis without correspondence. `Weyl.integrable` takes a
matching inner Levi from the nonempty orbit in each surviving class and
pulls back the integrability. On all other Levis the product is zero.
Given absolute integrability on the individual extensions and the pointwise
identity \(B=I-\epsilon(G)S\), `absolute_stable` obtains integrability of
the stable products when \(G\) is quasisplit. This justifies integration
of the pointwise identity in `formula`.

`Weyl.comparison` applies `Geometric.LeviCorrespondenceStatement` to those
integrated values. It expresses `total` at \(B\) as the sum of the inner
evaluations with their new Weyl ratios, less `total` at \(S\) in the
quasisplit case. Given a bijection of the Levis preserving ratios, with
changes of variables that also carry the stable family to the inner one,
`Alignment.total` reindexes the correction and `Alignment.integrable`
transfers its integrability. The hypotheses include the vanishing on
the particular spectral values, the orbit and measure identifications,
and the geometric comparison statement. This calculation does not
establish those identifications or construct the spectral data.
