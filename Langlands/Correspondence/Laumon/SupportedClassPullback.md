# Cartesian pullback of a supported class

Let the schemes in a cartesian square be separated and of finite type over a
field of prime characteristic different from \(\ell\). A class supported along
\(f\colon X\to Y\) with coefficient \(M\) is represented by a morphism
\(Rf_!\mathbf 1_X\to M\) in the bounded constructible category with
\(\overline{\mathbf Q}_\ell\) coefficients. Write \(f'\) for the base change
of \(f\) along \(g\colon Y'\to Y\) and \(g'\) for the map of supports.
`lowerShriekUnitBaseChangeIso` identifies \(Lg^*Rf_!\mathbf 1_X\) with
\(Rf'_!\mathbf 1_{X'}\) by compact-support exchange followed by the inverse
monoidal unit comparison for \(Lg'^*\).

`supportedClassPullback` applies ordinary pullback to the supported morphism
and precomposes with the inverse of this identification. This is an additive
map and is natural in \(M\). Horizontal pasting for compact-support exchange
and the monoidal unit formula identify successive pullbacks with pullback
along the composite, using the composition isomorphism on the coefficient.

For proper \(f\) and \(f'\), the normalized exchange carries the pulled-back
proper unit class of \(f\) to that of \(f'\). The proof applies ordinary
adjunction-unit base change and uses coherence of the unit comparisons around
the square. For a proper morphism \(r\) of supports,
`properSupportComparison` pushes a class forward by precomposition with the
proper unit of \(r\) and inverse compact-support composition. Preservation of
the proper unit and vertical pasting show that this operation commutes with
supported pullback.

The constructions use the six-functor API in
`WeilConjectures.TraceFormula.BaseChangeCoherence` and the proper unit class
from `WeilConjectures.TraceFormula.Specialization.ComponentUnitClass`.
