# The valuation of the completed maximal unramified extension

For a nonarchimedean local field $F$, let $U$ be its inertia fixed field in a separable closure and let $L$ be `CompletedField F`, the metric completion of $U$. In `Langlands.LocalGalois.Separable.UnramifiedCompletion`, the scoped instance `completedValuativeRel` compares elements of $L$ by their ultrametric norms. `completedValuativeExtension` follows from `norm_algebraMap_completedField` and `localNormedField_le`. The image of the valuation ring in $L$ is precisely the closed unit ball by `completed_integer_iff`.

`CompletedValuationStatement` asserts that the canonical map on value groups with zero from $F$ to $L$ is bijective, that the valuation relation on $L$ is discrete, and that its integer ring is a discrete valuation ring. For each $F$-automorphism of $U$, the extended automorphism of $L$ carries a scalar into the image of the integer ring if and only if the original scalar belongs to that image.

This is a local arithmetic input for the integral subgroups in the two point quotients of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2.1 and Proposition 8.2.5, printed pp. 143–144. The formulation uses the existing normed completion in either characteristic. It extends the value comparison for the inertia fixed field by density and uses isometry for invariance of the integral scalars.
