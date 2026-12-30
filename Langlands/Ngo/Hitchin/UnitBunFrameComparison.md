# Comparing arrows through frames

The `Framing` of `UnitBunFrames` admits restriction along any parameter map
$f:S\to T$. On a test $a:V\to X_S$, `downPt` uses the pullback adjunction to
identify a point of the restricted torsor with a point over $V\to X_T$.
`downPt_scalar` follows from equivariance of the pullback point equivalence and
the group comparison defining torsor restriction. For the line bundle, the equality
$f_Z\circ\ell_a=\ell_{f_X\circ a}$ of maps to $Z_T$ induces the isomorphism
`splitPull` from a single pullback to the iterated pullback. Here $f_X$ and $f_Z$
are the maps on the families. Postcomposing with this isomorphism gives the desired
frame with the same source line. The associativity identity
`Langlands.StackComposite.mapComp'_hom_comp_map_mapComp'_hom` implies
`splitPull_natural` after cancellation, hence `pullHom_split`. This proves
naturality of `Framing.restrict` on tests.

For two framed torsors $P,Q$ over the same parameter with lines $L,M$, an arrow
$v:L\to M$ acts on frames by postcomposition with $\ell_a^*v$. Transferring the
result back through the second framing gives `send` on points. The composition
and restriction formulas `GmFrame.pullHom_comp` and `GmFrame.pullHom_map` give
naturality. The scalar rule for the two framings gives equivariance. Evaluating
at the identity point of $P$ therefore defines an equivariant scheme morphism.
Naturality applied to each point proves `sendMap_apply`. Since an equivariant
map of torsors is invertible by `FppfTorsor.EquivariantMap.toHom`, this defines
`lift` in the groupoid.

Apply `lift` to identity arrows on the lines to compare $P$ and $Q$ with the
canonical realizations of $L$ and $M$. Composing the fully faithful Hom equivalence
of `realize` with these isomorphisms gives `homEquiv`. Its action on frames follows
from `canonical_map` and `lift_apply`. Equality on frames determines a morphism by
injectivity of evaluation at the identity point. Finally `transport` pulls a
framing along a torsor isomorphism by precomposing its evaluation on points.
