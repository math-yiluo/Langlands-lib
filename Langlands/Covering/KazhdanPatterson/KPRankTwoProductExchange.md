# Termwise Whittaker unfolding at an arbitrary argument

These lemmas give the sum of adelic Jacquet integrals needed for the rank-two product in Kazhdan and Patterson, *Metaplectic forms*, §II.2, p. 120.

`bound_flat` deduces the central transformation law from the inducing character, applies the rational torus majorant using `finite_support`, then includes the flat twist by multiplying the Iwasawa weights. `bound_translate` absorbs a fixed right translate in the constant by compact comparison. To bound any single rational diagonal, `bound_single` evaluates the sum estimate at a rational diagonal translate that converts a fixed representative to the desired tuple. The Iwasawa weight is unchanged by the rational product formula for the Borel height character. Applying `integral_tsum_kpJacquetIntegrand` to a singleton gives `integrable_jacquet`.

`unfold_at` follows `KPFlatWhittakerUnfolding` with an arbitrary argument of the Eisenstein series. The compatible unipotent splitting, rational Borel invariance and summable majorants allow genuine Whittaker unfolding. `exchange` expands the flat section as a sum over rational torus classes, then uses `integral_tsum_kpJacquetIntegrand` with the translated bound to integrate term by term.
