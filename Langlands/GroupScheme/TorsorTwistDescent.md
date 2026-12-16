# Descent with a parameter and the residual action

Let \(q:P\times_S Y\to Z\) be a twist by the \(H\)-torsor \(P\).
`IsTwist.exists_param` descends a natural formula \(a(w,p,y)\) on
points, invariant under simultaneous translation of \(p,y\), to a
morphism \(W\times_S Z\to V\). Here \(W\) and \(V\) are arbitrary
schemes over \(S\). The formula at the three projections gives a map
on the covering product. The map \(\mathrm{id}_W\times q\) is fppf,
hence an effective epimorphism. Its fibres have the same \(W\)-coordinate
and differ by diagonal translation on the other two factors, so
`CocycleTorsor.exists_desc` applies. `ContractedProduct.exists_param`
gives the corresponding result for balanced formulas.

Suppose now that \(H\) is commutative and \(Y=R\) is a \(G\)-torsor.
For a `TwistedTorsor` with representative map \(q\),
`residualAction` descends the formula
\[
 (h,q(p,r))\longmapsto q(p,hr).
\]
Commutativity ensures invariance. The action laws hold on representatives
and hence locally over every test, by `IsTwist.local_lift_ext`.
`residual_commute` shows that the action still commutes with \(G\) if
it did on \(R\). `residual_fixed` shows that an invariant equivariant
map stays invariant after descent. These facts permit another twist.

`EquivariantMap.toHom` upgrades any equivariant map \(a:A\to B\) between
torsors for the same group to an isomorphism. Simple transitivity gives
cancellation on points. On \(A\times_S B\), send \((x,y)\) to \(gx\)
where \(g\) is the unique element taking \(a(x)\) to \(y\).
Cancellation proves agreement over the fibres of the second projection,
so this map descends to an inverse by effective epimorphism descent.
