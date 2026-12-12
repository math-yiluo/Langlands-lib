# Rank-two Eisenstein Whittaker product expansion

`kpRankTwoEisensteinWhittakerProductStatement` proves `KPRankTwoEisensteinWhittakerProductStatement`, the product expansion in Kazhdan and Patterson, *Metaplectic forms*, §II.2, p. 120, for the Hilbert-symbol cover of \(\mathrm{GL}_2\) at \(c=0\). In the dominant range the finite-place Jacquet factors are multipliable for every rational diagonal tuple. At the argument represented by \(x\), the Whittaker coefficient is a nonzero constant times the sum over the rational diagonal quotient of the archimedean product times the finite-place infinite product.

`RankTwoProduct.productAt` proves the formula using two properties of the cover. At tame finite places, a torus element commuting with the integral lifted torus decomposes into a power-center element and an integral torus element. Globally, the rational power center contains the indicated scalar-power subgroup. The final specialization uses `kpLocalTameTorus_decomposition_of_commutes` and `torusScalarPowerSubgroup_le_kpRationalPowerCenterTorus` with the rational splitting from the statement.

By `family_eq`, centrality and bounded exponent of the kernel identify the given unipotent lift family with the canonical one. Choose a covolume-one adelic Haar measure. `exists_tendsto` in `KPRankTwoProductHaar` supplies a nonzero measure comparison constant \(d\). If the inverse rational Weyl lift is the central element \(a\) times the supplied Weyl lift, take
\[
 \kappa=\varepsilon(a)d.
\]
These choices precede the inducing data, section, spectral parameter and evaluation point.

`bound_flat` in `KPRankTwoProductExchange` uses the support estimate from `KPRankTwoProductSupport` and gives the central transformation law of the section. The height twist factors through the projection, so the flat section has the same central law. `integrable_jacquet` supplies integrability for every diagonal and right translate. Thus `combine` in `KPRankTwoProductCoordinates` applies to the assumed tensor factorization of the flat section. It uses `KPRankTwoProductConvergence` to prove multipliability even if the archimedean product vanishes. Finally `exchange` unfolds and integrates the rational torus sum term by term. Substituting the local product for each representative and extracting the common scalar gives the formula.
