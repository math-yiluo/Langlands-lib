# Finite expansion on the displayed pairs

`HeckeDisplayedStatement` refines the spherical expansion in Arthur, *The Endoscopic Classification of Representations*, §3.3, (3.3.2)–(3.3.3), pp. 138–140, to retain the infinitesimal characters within a fixed radius as in §3.2, (3.2.3), pp. 134–135. The refinement permits comparison with the selected operators indexed by the same pairs. It is derived from the stated results on semi-finite spectra, fixed vectors, summation, support and convolution.

Fix a chart `X.TestChart T K` as in `HeckeTestChart`. This specializes to the trivial central subgroup (compare Arthur §3.2, p. 136). The twists, infinite compact and outside levels agree. The twist preserves the infinite compact and acts on the finite factor by a continuous homomorphism.

Assume also a linear map $e$ taking each Hecke test to an adelic test with the same underlying function. For semi-finite coefficients $d$, the statement gives linear forms $L_t$ on the entire Hecke space with value `HeckeRegroup.piece` at $e(f)$. For each display $U$ at $V$ and real $t$, use the set
$$
 \{ (\nu,c)\in U.\mathrm{pairs}\mid \|\operatorname{Im}\nu\|=t\}.
$$
Here `HeckeOrigin.Display` supplies a compatible family realizing each spherical character on the display and includes every pair whose restricted coefficients are nonzero. The statement is conditional on a display wherever this expansion is used.

## The map at one level

`HeckeDisplayed.AtShell` specifies a linear map $Q$ on the level tests with values in finitely supported functions on this set. Its coordinate at $(\nu,c)$ is the actual trace of the part at $(\nu,c)$ on the corresponding adelic test. Its coordinates sum to $L_t(f)$. For each Hecke bound a single finite set contains all the supports of $Q(f)$ on tests satisfying that bound. For spherical $h$ outside $V$ a test $g=h*f$ exists at the same level, and its coordinate at each pair is the coordinate of $f$ multiplied by the transform of $h$ at that pair's family.

## Restricting the sum

`intoShell` injects the displayed index set into the product of the infinitesimal shell and all spherical characters. `outside` proves that an omitted pair has zero trace, since a nonzero trace would give a nonzero restricted coefficient. With the chart, `support` pulls the uniform bound of `HeckeShellTypes.finite_shell` back along this injection.

`at_shell` restricts the pair linear forms to the level and uses `linear` to collect the coordinates. Each level test satisfies some Hecke bound. The shell bound therefore also gives summability on the full product, which permits the unordered sum in `HeckeBiInvariantStatement`. Restriction along the injection preserves that sum. The convolution formula follows from `HeckeConvolutionStatement` applied with the realizing families of the display. The level equality in the chart ensures that the outside compact fixes level tests on the left, as required for summation. The argument allows general spherical factors there.
