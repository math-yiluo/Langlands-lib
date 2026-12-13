# The uniform character bound for connected limits of discrete series

`ConnectedLimitCharacterBoundStatement` concerns an irreducible Hilbert realization δ of a limit of discrete series of a connected linear real reductive group. Given a Borel Haar measure μ on the zero group, it asserts the existence of a regular character function Θ for δ and μ with

\[
  |D(x)|^{1/2}\,|\Theta(x)|\le C
\]

at every regular element of the zero group, for one nonnegative real constant C. Here `D` is `RealReductiveGroup.weylDiscriminant`. The compact Cartan in `IsLimitOfDiscreteSeries` makes the zero group the whole group and the split component trivial. The test functions for `IsRegularCharacterFunction δ 1 μ Θ` are therefore all smooth compactly supported functions. In particular the trace identity includes tests meeting the singular set. The assertion allows any Hilbert norm defining the continuous representation. It imposes no extra condition on the singular roots.

## Derivation

Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 10.36, printed p. 372, gives the locally integrable representative of an invariant eigendistribution, analytic on the regular set. Applied to the global character, this gives the regularity and integration properties used here. Theorem 12.26(a), printed p. 460, and its proof on p. 462 use boundedness of the translated character numerator on each Cartan. Remark (2), p. 461, explains descent from the simply connected complexification case. The bound is the intermediate conclusion before the application of Theorem 12.23, p. 456.

At a regular Cartan element the first nonzero coefficient of the shifted adjoint characteristic polynomial is the determinant of one minus the adjoint action on the quotient by the Cartan algebra. The Cartan block contributes only a power of the polynomial variable. Pairing opposite roots identifies the absolute square root with the modulus of the Weyl denominator. This removes any choice of phase. Taking a maximum over the finitely many Cartan conjugacy classes and using conjugation invariance gives the displayed form. Transport to the chosen Haar measure scales both sides of the trace identity equally.

The bound includes the noncompact Cartans. Its derivation needs control of the exponential terms on each component under translation. In particular the dual chamber directions in (12.17), printed p. 435, need not themselves be roots. This module states the bound without proving the translation argument or the character existence assertion.

Source `knapp-1986-representation-theory-semisimple-groups`, SHA-256 `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
