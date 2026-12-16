# Framed classes from loop cosets

For a flat, locally finitely presented group \(G\) on the disc,
`Langlands.GroupScheme.Loop.cosetMap` is the natural map
\[
  G(A((t)))/G(A[[t]]) \longrightarrow \operatorname{Gr}_G(A)
\]
to framed fppf torsor classes. Here division is by the image of the
positive loop homomorphism. This is the map underlying the quotient in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.1, p. 39.
The construction on arbitrary coefficient rings makes no assertion of
surjectivity. `uliftFunctor` places the cosets in the universe of
framed torsor classes.

`ofLoop` uses the regular left torsor with the loop \(g\) itself as the
punctured section, via `loopEquiv`. By evaluation at the unit every
equivariant isomorphism of regular left torsors acts by right
multiplication by an integral section \(a\). Its restriction to the
puncture is given by the positive loop homomorphism \(i\), according
to `restrict_positive`. The frame \(g\) goes to \(h\) exactly when
\(i(a)=g^{-1}h\). Conversely such a section produces an isomorphism
by `FppfTorsor.ofSection`. This proves `ofLoop_rel_iff`, so `ofCoset`
descends to the indicated quotient.

To verify naturality, the comparison of the two base changes of \(G\)
identifies the pulled back regular torsor with the new regular torsor.
Equivariance is preservation of multiplication. Projecting to \(G\)
and using `pullbackComparison_hom_fst` shows that the transported
punctured section corresponds to the loop obtained by the coefficient
map. `ofLoop_map_rel` gives the required framed isomorphism, and quotient
induction yields `ofCoset_natural`.
