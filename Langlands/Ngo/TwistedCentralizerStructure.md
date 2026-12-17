# The regular centralizer on a pinned outer twist

`Langlands.Ngo.TwistedCentralizerStructureStatement` formulates the structure
of \(J\) from Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.1,
pp. 29–30, for descent along the torsor of frames.

Start with a split pinned group over a field satisfying `GoodCharacteristic`.
On a scheme \(S\) over that field, take a toral twist and a pinned group
twist for the same étale right torsor. Assume a `ToralTwist.KostantPair`,
which supplies the split characteristic map and Kostant section together
with maps on the twists compatible with the split maps in every frame.

For the relative adjoint action, let \(J\) be the pullback of the stabilizer
along the twisted section. The assertion is that \(J\) is affine, smooth
and commutative over the twisted characteristic base. For every test
scheme \(T\) over \(S\) with a frame and every split parameter \(x\) on
\(T\), the split regular centralizer pulled back by \(x\) is isomorphic
as a group scheme over \(T\) to \(J\) pulled back by the parameter in
that frame. This last assertion makes explicit the local identification
underlying descent.
