# Sections of associated bundles under iterated pullback

For a group scheme \(G/S\), a scheme \(V/S\) with a left action,
and a torsor \(P\) under \(G_T\) on \(T\to S\), `SectionMap` is the
type of equivariant morphisms \(P\to V_T\). This is the equivariant
map description of the sections used in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§3.2–3.3.

`value` evaluates the map on a point of the torsor over a test scheme,
viewing the result as a point of \(V\) over the original base. It
respects both precomposition and the group action. `projection` is
the underlying morphism to \(V\). A torsor isomorphism transports a
section by precomposition.

For \(U\to T\) with a specified composite \(U\to S\), `pull` gives
the section for the pulled-back torsor after identifying its group
with \(G_U\). The morphism is obtained from the two projections of
the pullback. The pullback comparison preserves the projection to
the original group scheme, which gives equivariance. `value_pull`
and `projection_pull` describe its evaluation and its projection.
