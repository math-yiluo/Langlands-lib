# A geometric generic point test for the normalized disc map

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§3.8 and
4.8–4.9, the comparison with the normalized torus is used both over
the regular locus and on completed local rings. This criterion links
those two uses in the setting of `CameralPicardDiscs`.

For a cameral arc \(\alpha\) over \(R=\Omega[[t]]\), write
\(F=\Omega((t))\) and \(L=\overline F\). Given a map \(f:G\to H\) of
commutative groups over \(R\), `IsCameralDiscMapOnGenericPoints` asks
for finiteness of the cameral algebra, the integral source comparison
\(g\) with the cameral fixed Weil functor, the target identification
\(d\) with the normalized fixed Weil functor, and `TangentComparison`
for \(g\). The equation comparing \(f\) with the composite of \(g\),
pullback along normalization and \(d^{-1}\) is imposed solely on
\(G(L)\). The isomorphism of \(g\) on the generic fibre is a consequence
in the theorem below.

`CameralPicardDiscsOfGenericStatement` concerns a smooth geometrically
connected curve of relative dimension one, a geometric parameter of
the twisted base for a reduced datum in `GoodCharacteristic`, and
a morphism of smooth affine commutative groups on the geometric
curve. Assume its regular open is nonempty and the morphism becomes
an isomorphism there. At every point outside this open, assume the
point test above and the equation identifying the arc in compatible
line and torsor frames on the **same** formal disc. Then the full
`CameralPicardDiscs` condition holds. In particular the map equals
the reconstructed integral morphism on each such disc. The source
and target comparisons and the geometric point equation remain
inputs.
