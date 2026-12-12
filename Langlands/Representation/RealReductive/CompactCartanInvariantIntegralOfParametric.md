# The constant-family case of compact Cartan regularity

`Langlands.RealReductive.compactCartanInvariantIntegralOfParametric` proves
`CompactCartanInvariantIntegralOfParametricStatement` at universes `u` and `v`.

The proof applies each of the parametric clauses to `a ↦ f` on the one-point real normed
space `PUnit` in the required universe. The derivatives of this family are `f` in order
zero and the zero function in every positive order. The Schwartz seminorm at an arbitrary
real exponent `s` is bounded by the seminorm with exponent `max s 0`, since the Cartan
length is nonnegative. This supplies the locally uniform bounds for the constant family.

For regularity and extension, evaluating the joint witness at the unique parameter
restricts its lifted exponential pullback by `Y ↦ (Y, a)`. Its order-zero identity gives
agreement with the invariant integral at regular points. For the seminorm clause, the proof
starts with any smooth representative in the constant theorem and views it as independent
of the parameter. Its positive-order derivative identities follow from the orbital
integral of zero, and order zero gives the required bound with the parametric constants.

The three clauses recover the single-function assertions corresponding to Wallach,
*Real Reductive Groups I* (1988), Theorem 7.4.6, printed p. 247
(`wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`), and Bouaziz,
*Intégrales orbitales sur les groupes de Lie réductifs* (1994), §3.2, condition I2 and its
application to orbital integrals of test functions, printed pp. 579–580
(`bouaziz-1994-real-group-orbital-integrals`, SHA-256
`cfbb91a619bf7ca8de4972e9fa4b533bcaa32e52a52aefede77afa4e9d6ed833`).
