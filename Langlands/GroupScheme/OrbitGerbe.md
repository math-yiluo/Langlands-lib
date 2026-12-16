# The quotient groupoid of a single orbit

`FppfTorsor.OrbitGerbeStatement` is the fibrewise version of the
neutralization in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§2.2, Proposition 2.2.1, printed p. 31. It isolates the groupoid
calculation for an arbitrary action over a scheme. For the regular
adjoint orbit the chosen point is the value of the Kostant section.

Let \(G\) act on \(Z\) and \(y\) be a section. Suppose that \(H,G\)
are smooth affine group schemes and \(k:H\to G\) identifies \(H\)
with the stabilizer of \(y\) on all tests (`IsOrbitStabilizer`).
There is a fully faithful functor from fppf \(H\)-torsors to the
quotient groupoid of \(Z\) by \(G\). Its essential image consists of
the pairs \((P,a)\) with a frame fppf locally, meaning a point of the
\(G\)-torsor \(P\) at which the equivariant map \(a:P\to Z\) equals
the pullback of \(y\). A single flat surjective locally finitely
presented cover suffices in the definition `HasLocalFrame`.

`IsOrbitInduction` also requires a natural map from each \(H\)-torsor
\(Q\) to the underlying \(G\)-torsor of its image. It is equivariant
via \(k\) and lands in the frames (`IsFrameMap`). These conditions
describe the functor on a fixed base. The statement does not assert
coherence under changes of base.
