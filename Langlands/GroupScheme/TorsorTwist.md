# Contracted products of left torsors

Let \(P\) be a left fppf torsor under \(H\) over \(S\), and let \(Y\)
be an \(S\)-scheme with a left \(H\)-action. `IsTwist P q` means that
\(q:P\times_S Y\to Z\) is invariant under the diagonal action and that
\((\mathrm{pr}_1,q):P\times_S Y\to P\times_S Z\) is an isomorphism.
This is the associated bundle convention obtained by turning the action
on \(P\) into a right action via \(p\cdot h=h^{-1}p\). In particular
\(q(p\cdot h,y)=q(p,hy)\).

The definition expresses the usual trivialization over \(P\). It gives
the following properties without a global choice of a point.

* `IsTwist.fppf` factors \(q\) as the displayed isomorphism followed by a
  base change of \(P\to S\), so \(q\) is fppf. Its underlying morphism of
  schemes is an effective epimorphism.
* A point \(p\in P(T)\) induces `pointEquiv`, a bijection
  \(Y(T)\simeq Z(T)\) taking \(y\) to \(q(p,y)\). To invert it, lift
  \((p,z)\) along the trivialization and take the second projection.
  Given two representatives, simple transitivity determines the unique
  element of \(H(T)\) carrying one first coordinate to the other. By the
  bijection and invariance, it also carries the second coordinates to each
  other exactly when the images agree. This proves `fiber_iff`.
* `existsUnique_desc` uses that fibre criterion and effective epimorphism
  descent in the slice to give the universal property for invariant maps
  into any \(S\)-scheme.

For a left \(G\)-torsor \(R\) with a further left \(H\)-action,
`TwistedTorsor P R` records a left \(G\)-torsor \(Q\) and a twist map
\(q:P\times_S R\to Q\) satisfying \(q(p,gr)=gq(p,r)\).
`TwistedTorsorStatement` asserts existence over every scheme \(S\)
when \(H,G\) are affine over \(S\) and the two actions on \(R\) commute
on every test scheme. This is the descent problem for \(R\) over the
cover \(P\to S\), with transition automorphisms given by the unique
translations between points of \(P\). The commutation condition makes
them \(G\)-equivariant. `FppfTorsor.affine` supplies the affineness of
both torsors in this setting. The existence assertion is formulated here
separately from the proved consequences of a trivialization.
