# An integral model from comparison on affine tests

Let \(G,H\) be affine group schemes over a ring \(R\). Suppose given a
natural transformation \(\alpha:G(-)\to H(-)\) of their group-valued
functors on commutative \(R\)-algebras. For an \(R\)-algebra \(S\), assume
that its restriction to \(S\)-algebras is an isomorphism.

`AffinePointComparison.isIso_baseChange_map` proves that the morphism
\(f:G\to H\) reconstructed from \(\alpha\) becomes an isomorphism over
\(S\). In detail, `scalarIso` identifies the points of the base change
with the restriction of the point functor. `scalarIso_comp` proves its
naturality in the group by composing a point of the pullback with the
first projection. Conjugating the restricted transformation by these two
identifications gives an isomorphism of the point functors over \(S\).
Both base changes are affine. Reconstructing the isomorphism of group
schemes and comparing on all affine points identifies its forward map
with \(f_S\).

For a domain \(R\) with fraction field \(F\), take \(S=F\) and assume
\(H\) smooth. `IntegralModel.ofAffineComparison` gives an integral model
of \(G_F\) with underlying group \(H\). Smoothness supplies flatness and
local finite type. The identification of its generic fibre is
\(f_F^{-1}:H_F\to G_F\). `ofAffineComparison_compatible` proves that
composing \(f_F\) with this identification gives the identity.

This construction isolates a step in the comparison with the normalized
cameral cover in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), pp. 48–49, §3.8. In that application the
comparison is specified on affine test algebras. The construction uses
only the indicated functorial and smoothness hypotheses. It makes no
claim of a Néron mapping property.
