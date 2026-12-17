# Contravariance of normalization quotient sections

For \(\xi:Z\to Y\) write \(Q_\xi\) for the cokernel of
\(\mathcal O_Y\to\xi_*\mathcal O_Z\). To compare the operators defining
`equivariantNormalizationDefect`, one needs transport along a square
\(\xi' p=f\xi\) without any invertibility assumption. The function `pull`
evaluates `normalizationQuotientTransport` on the top open. Its source is
\(\Gamma(Y',Q_{\xi'})\) and its target is \(\Gamma(Y,Q_\xi)\).

`transport_π` computes the transport after the cokernel projection.
`pull_id` and `pull_comp` first work with sheaf maps, cancelling this
epimorphism. For composition the maps on the direct images of structure
sheaves compose by the formula for `Scheme.Hom.appLE` on nested opens.
Naturality of the comparison for a composite direct image then gives the
identity on quotient sheaves. Evaluating on sections gives the composition
law. This argument needs no surjectivity of a map of global sections.

`pull_square` compares two factorizations of the same square. For a square
of isomorphisms `bijective_pull` uses the inverse square. When both bases
are over the same affine scheme and the bottom map is over that scheme,
`linear` uses compatibility with the structure ring map to give the
corresponding linear map on relative global sections `Sections`.
