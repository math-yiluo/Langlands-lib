# Supported restriction to an open and closed component

For a supported morphism \(Rf_!\mathbf 1_X\to M\), restriction to an
open subscheme \(j\colon B\to X\) uses the normalized counit
\(Rj_!\mathbf 1_B\to\mathbf 1_X\). Exceptional adjunction transposes it to
open purity on the unit followed by composition of exceptional inverse
images. With dualizing coefficients, this yields the usual restriction
of the Borel–Moore section.

When \(j\) is proper as well as open, the normalized counit splits the
proper unit class. The clopen adjunction calculation in
`WeilConjectures.TraceFormula.LocalTerm` gives the splitting and shows
that ordinary pullback by \(j\) carries the resulting projection to the
identity. If the component is an inverse image of an ambient open,
proper-support base change then identifies pullback of the restricted
class with pullback of the original class. An equality involving a
proper change of supports can be checked on this ambient open when the
supports themselves are unchanged.
