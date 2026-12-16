# Equivariant maps on contracted products

Let \(P\) be an \(H\)-torsor, \(R\) a \(G\)-torsor with a further
\(H\)-action, and \(D\) a `TwistedTorsor P R` with quotient map
\(q:P\times R\to Q\). All products are over the base scheme.

If \(V\) is a \(G\)-scheme, a diagonal \(H\)-invariant map
\(P\times R\to V\) which is \(G\)-equivariant in its second argument
descends to a unique \(G\)-equivariant map \(Q\to V\).
`existsUnique_equivariant` first descends the underlying morphism by
`IsTwist.existsUnique_desc`. To test equivariance at \(z\in Q(T)\),
`IsTwist.local_lift_ext` pulls back along the effective epimorphism
\(T\times P\to T\). There the second projection gives a point of \(P\),
so `pointEquiv` writes the restriction of \(z\) as \(q(p,r)\).
The two equivariance formulas for \(q\) and the given map then agree.

In particular an \(H\)-invariant equivariant map \(a:R\to V\) gives
`D.descend a hi` characterized by \(q(p,r)\mapsto a(r)\).
`q_descend` and `lift_descend` give the scheme and point formulas.

Given twists \(D,E\) and isomorphisms \(u:P\to P'\), \(v:R\to R'\)
of the respective torsors, `Compatible H v` asks that \(v\) also
intertwine the \(H\)-actions. `D.map E u v hv` descends
\((p,r)\mapsto q_E(u(p),v(r))\). Descending the inverses in turn
gives its inverse. Testing on representatives proves the identity
and composition laws `map_id` and `map_comp`, and `map_descend` proves
compatibility with the descended maps to \(V\). Taking both input
isomorphisms to be identities also compares different choices of twist.
