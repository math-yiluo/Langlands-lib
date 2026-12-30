# Recovering chart root vectors from a labelled split torus

Let \(j:l\hookrightarrow K=F^{\mathrm{sep}}\) be a field embedding over
\(F\), and let \(p\) be a split pinning of \(G_l\) with Levi coordinates
\(L\) for the same datum and root set as the chart \(C\).
`Chart.MatchesTorus` requires that each \(l\)-point of the torus of \(p\)
maps in \(G(K)\) to a point of the chart torus, with the same character
values along \(j\) for every label in the ambient character lattice.
This is a pointwise comparison defined for use with the chart expansion
and the root-vector hypothesis of `Chart.exists_chevalleyLieCoordinates`.

`Chart.MatchesTorus.exists_root` assumes this comparison and
`Chart.RationalOver`. For each root \(a\) it finds a vector in the
\(L(\alpha_a)\)-weight space over \(l\) whose image by `lieAlongEmbedding`
is the specified vector `C.root a`.

The argument adapts the character separation and eigenvector calculation
from `FacetProjectionProof` to the points over \(l\). The field \(l\)
is infinite because it contains \(F\). Given two different labels, an
integral linear functional takes different values on them. The corresponding
integer powers differ on some element of \(l^\times\).
`exists_torus_characterValue_eq` realizes these powers on the split torus.

Choose a nonzero vector \(v\) in the desired weight space, which has
dimension one. `Chart.RationalOver.exists_coordinates` expresses its
geometric image in chart coordinates with all coefficients in \(j(l)\).
By compatibility of the adjoint action with field extension, acting on
this image by a matching point is scalar multiplication by the value of
the desired character. On the other hand `Chart.adjoint_point_expand`
fixes the toral component and multiplies each root component by its own
character value. Injectivity of the chart expansion and separation of
characters therefore kill the toral component and all roots except \(a\).
The image is \(j(z_a)\,C.\mathrm{root}(a)\) for \(z_a\in l\). Injectivity
of `lieAlongEmbedding` implies \(j(z_a)\ne 0\), so \(z_a^{-1}v\) gives the
required vector.
