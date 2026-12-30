# Compatible source measures on an intermediate twisted Levi

`IntermediateSourceStatement` is the measure construction needed when a face of a system of parabolics inserts an intermediate twisted Levi between two measured source spaces. It is an internal consequence of regular centralizer comparisons and Iwasawa normalization.

Let $N\to X$ be a measured source Levi inclusion over a nonarchimedean local field of characteristic zero. Suppose its Levi group scheme inclusion and twisted map on points factor through an intermediate group $G$ with twist $\beta$, via two systems of `LeviCoordinates`. The two factorizations are required by `LeviCoordinates.Nested`. The group $G$ is affine and locally of finite type over the field.

The assertion is that $G$ admits `Source` data with convergent orbital integrals for which both given systems of coordinates satisfy `CanNormalizeChart`. Thus for any compact subgroups giving the two respective Iwasawa factorizations one can obtain measured inclusions using the same intermediate source. This includes compatibility with the given endpoint measures on neutral centralizers at every point regular on the corresponding pair of spaces. No choice of intermediate character or centralizer measures is prescribed in advance.
