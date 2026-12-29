# The covering Levi and the ambient central summand

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3, p. 151 and §5.4, pp. 152–154, uses a central summand and the preimage of a Levi under the simply connected derived cover of the ambient connected centralizer. `FrameLeviCover i` realizes this convention for a split-torus Levi $i:H\to G$. The group $P$ is the entire inverse image in $C=G_{\rm sc}$, and $f:P\to H$ is the restriction. The definition does not require $P$ to be semisimple.

`exists_of_cover` uses `splitTorusCentralizerCoverPreimage` for a specified cover. Its auxiliary torus and derived cover of $H$ exist since the split torus centralizer is connected reductive. The range equation and the commuting square give `LeviPreimage`. `exists_of_levi` first chooses a simply connected derived cover of $G$.

## Differential and centrality

In characteristic zero `central` turns Lie centrality into equality of the full element centralizer with the ambient group. The adjoint differential in finite coordinates shows that every tangent lies in the Lie algebra of the centralizer. Its closed representative is smooth by Cartier's theorem. Equality of Lie algebras implies equality of subgroups inside the smooth connected ambient group.

`injective` proves injectivity of $df$ over every coefficient algebra by composing with the two embeddings and using injectivity of the ambient cover differential. `lift` tests membership on dual numbers in the inverse image square. If $di(x)$ is in the differential image of the ambient cover, then $x$ lies in the differential image of $f$.

`split_vector` uses the complement of the ambient cover differential given by `CoverDifferential.complement`. For $x$ in the rational Lie algebra of $H$, its image has a central component $Z$. By `central` this component is fixed on every scheme test, so its dual number lies in the centralizer defining $H$. Lift $Z$ to $z$ in the Lie algebra of $H$ and apply `lift` to $x-z$. This gives $x=df(w)+z$ with $w$ rational in the covering Levi and $di(z)$ fixed by the full ambient group. The statement concerns the algebraic splitting before any comparison with integral lattices.
