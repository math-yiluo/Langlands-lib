# Simultaneous lissity on transverse parameters

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.7 and 8.8.3–8.8.6, uses the transverse locus for the first comparison of stable summands. The torsor description there gives a comparison of traces, which precedes the use of the support theorem. For the pointwise comparison in `PointwiseDefectComparison` one can work on a smaller common open.

## The common open

`CameralChartData.lisseTransverseThreshold` concerns two cameral charts on a smooth proper geometrically connected curve over a finite field. For twists of sufficiently large degree, take affine representatives of both bases with locally noetherian spectra. The test scheme is reduced and irreducible of finite type over a finite field and maps flatly to both representatives. The two bounded constructible complexes on the test scheme are arbitrary.

Generic lissity for the first complex gives a nonempty smooth open of fixed relative dimension. Apply generic lissity to the second inside it, then shrink twice using `affineTransverseThreshold`, once for each chart. Local freeness of the ordinary cohomology sheaves persists under restriction by compatibility of pullback with ordinary cohomology. The range criterion for `SimpleOn` preserves the first simplicity result at the second shrinking. The resulting affine open is irreducible, smooth, and works simultaneously for both complexes. The maximum of the two geometric bounds is independent of the complexes and of the test scheme.

## Application to pointwise data

`SimpleAtLift` tests the section at every point of the curve over the geometric lift used by smooth monodromy at a finite point. `HasSimpleTorsors` asks for `TransverseAt` on such simple pairs on smooth irreducible affine opens where the complexes are lisse in cohomology. This includes the Frobenius-compatible stalk descriptions and a finite surjection between the neutral groups.

For a separated test scheme and invertible coefficient prime, `simplePointwiseThreshold` applies the preceding open construction and tests its two `SimpleOn` conclusions at the chosen lifts. This supplies the open and all the stalk data required by `HasPointwiseData` from `HasSimpleTorsors`. The bounded-defect marked realizations on flat neighbourhoods are a separate hypothesis at every point of the test scheme, including its complement of the chosen open. The theorem constructs neither those realizations nor the simple-fibre torsors.
