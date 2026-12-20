# Changing valued coefficient fields in a local Picard quotient

Let \(J\) be a commutative group scheme over a valued field \(F\), and
\(M\) an integral model over its valuation ring. For an extension \(L\)
of valued fields, `PicardPoints M L` is the quotient of \(J(L)\) by the
image of \(M(\mathcal O_L)\).

`rationalTransport` changes coefficients along an \(F\)-isomorphism
\(e:L\to E\) by applying the point functor to the induced isomorphism of
coefficient algebras. `MatchesTransport` means that the map between
quotients sends the class of each point to the class of its transport.

`PicardTransportStatement` assumes \(e\) identifies the two valuation rings.
It asserts that transport sends extensions of base points to extensions of
the same points and preserves and reflects membership in the integral
image. There is a unique multiplicative equivalence of quotients matching
transport. It intertwines the actions of any pair of coefficient
automorphisms that preserve and reflect integrality and are intertwined
by \(e\). It also commutes with projections to another model whenever
both projections act by the identity on generic representatives.

This is an internal change of coefficients for the local counting problem
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2. In particular
the projection condition applies to `neutralProjection` by its formula on
classes. The assertion concerns points and does not impose a topology on
the quotient.
