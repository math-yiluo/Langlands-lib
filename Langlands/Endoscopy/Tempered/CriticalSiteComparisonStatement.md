# The ordinary comparison on the determinant cover

`CriticalSiteComparisonStatement` specializes `SiteComparisonStatement` at a site $j$ of the cover `CriticalTrace.Cover` of a linear parameter. The comparison uses the spectral expansion, simple sites and ranks of `CriticalRow.Predictions`, with the second and third regrouping universes set to zero. The parameter image $ψ$ at $j$ is generic.

Let $m$ be the prediction on the cover at $j$ if $j$ is the distinguished site or the double condition holds, and zero otherwise. Let $H$ be the stabilizer of $ψ$ in the outer group $O$, $B$ the barred centralizer, and $S$ the component group. Put

$$
c_0 = [O:H]\,|S|^{-1}\,σ(B^0).
$$

The equality of the prediction `predict` at $j$ with the principal form `SitePrediction.form` is equivalent to the test

$$
m(f\otimes g)=c_0\,L_{\mathrm{endo,here}}(1,f)\,L_{\mathrm{endo,away}}(1,g)
$$

for all symmetric tests at the chosen finite place and all complementary tests. If the multiplicity matrices are `PlaneBlocks` for a regular pattern, then $c_0=0$ and this test is equivalent to $m=0$. This covers a single doubled plane as well as the case of several blocks. Other generic cases retain the displayed test with its full index and sigma factor.

Under this product test the general comparison and its listed prerequisites give the `regroup` clause of `onSupport` with `Criteria.chosen`. The additional assumptions are the dual group, parameter, local signs, descending fibres and normalizer data of `SiteComparisonStatement`, cofinal realizations of the lower induced packets and the multiplicities, characters and matching of the lower transfers. These concern the same spectral expansion and parameter. The conclusion includes the determinant character equality required at a chosen site. It does not construct these data or identify the predicted form with the same-degree stable distribution.

This is a specialization of `SiteComparisonStatement` using the support calculation in `CriticalComponentsStatement`, the generic sign of `AdjointSignStatement` and the finite-place product theorem. The cover and zero extension are those of `CriticalCoverStatement` and `CriticalPredictionsStatement`.
