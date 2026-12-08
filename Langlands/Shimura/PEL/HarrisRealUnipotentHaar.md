# Haar measure in real unipotent exponential coordinates

`harrisRealUnipotentHaar` is the pushforward of additive Haar measure on the
positive Witt Lie algebra \(\mathfrak n\) along the exponential homeomorphism
of `HarrisRealUnipotentChart`. The theorem `isHaarMeasure_harrisRealUnipotentHaar`
proves that this is a left Haar measure on the real unipotent radical \(N\).

The group law in `HarrisRealUnipotentBCH` expresses left translation by
\(\exp X\) as the composition of the map \(Y\mapsto Y+\tfrac12[X,Y]\)
and addition by \(X\). The bracket term is central and constant on cosets of
the center \(Z\) of \(\mathfrak n\). For any such central correction, a linear
complement \(W\) to \(Z\) identifies the map with translations in the
\(Z\)-fibres of \(W\times Z\). The product measure is preserved by these
translations. Additive Haar uniqueness transfers the equality from the product
measure to the chosen additive Haar measure on \(\mathfrak n\).

For \(p\) in the real isotropic-line stabilizer, `harrisRealUnipotentDisplacement`
is the map \(u\mapsto p^{-1}u^{-1}pu\). Set
\(L=1-\operatorname{Ad}(p^{-1})|_{\mathfrak n}\). If \(L\) is injective, finite
dimension makes it an automorphism. The adjoint action preserves brackets, so
\(L\) and its inverse preserve the center. In exponential coordinates, the
displacement becomes \(L\) followed by the map with central correction
\[
  X \longmapsto -\tfrac12[
    \operatorname{Ad}(p^{-1})L^{-1}X,\ L^{-1}X].
\]
This correction is constant on center cosets. The resulting translations
preserve additive Haar measure, while the invertible linear map \(L\) scales
it by a positive constant. The theorem `map_harrisRealUnipotentDisplacement`
transfers this measure identity to \(N\).
