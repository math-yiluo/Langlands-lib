# Local isomorphisms from prime-to-residue-characteristic powers

In [Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), p. 25, the paragraph before Theorem 1.12.7 uses an isogeny of the regular centralizer tori to match Haar measures. [Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Remark 17.7, p. 173, explains the local isomorphism by the inverse function theorem. The statements here give an elementary criterion suited to a rational torus map after clearing denominators in both directions. They concern the compact open subgroups used in `Langlands.Ngo.Nonstandard.HaarTransport`.

## Powers on a pro-p subgroup

`ProPPowerStatement` says that \(x\mapsto x^n\) maps a pro-\(p\) subgroup of a Hausdorff topological group bijectively onto itself if \(p\) and \(n\) are coprime. This concerns the power map as a function, even in a noncommutative group. The motivation is that the open normal quotients are finite \(p\)-groups, where `IsPGroup.powEquiv` applies. Open normal subgroups form a basis at the identity. Thus the quotients detect injectivity and give density of the image, and compactness gives closedness.

## Inverses up to a power

`PowerInverseStatement` concerns continuous homomorphisms \(f:G\to H\) and \(g:H\to G\) between Hausdorff topological groups with open pro-\(p\) subgroups \(U,V\), respectively. Suppose that both composites are the \(n\)-th power map with \(p\nmid n\). The conclusion gives `IsCompactOpenIso` for each homomorphism on some compact open subgroup of its source. This means a continuous map injective on that subgroup with open image there.

Indeed the first composite detects injectivity on \(U\). On \(V\) the power map is a continuous bijection of a compact Hausdorff space, hence a homeomorphism. The powers of \(V\cap g^{-1}(U)\) give a neighborhood of the identity in \(f(U)\), making the subgroup \(f(U)\) open. The two directions are symmetric.

## Local fields

`LocalFieldIsogenyStatement` specializes the criterion to two morphisms of affine group schemes over a nonarchimedean local field, each group scheme admitting an integral model. The composite identities are required on rational points with exponent coprime to the residue characteristic. The conclusion uses the canonical topologies on rational points. The integral models supply open pro-\(p\) subgroups through positive congruence levels, as in `IntegralModel.localField_isProP_congruenceSubgroupAt`. Constructing the morphisms from the character lattices of particular tori is a separate step.
