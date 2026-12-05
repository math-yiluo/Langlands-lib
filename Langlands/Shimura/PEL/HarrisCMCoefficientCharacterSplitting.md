# The central-character decomposition of the Harris coefficients

For the complexified algebraic coefficient representation
\(W_{\mathbb C}=\mathbb C\otimes_K W\), the theorem
`cmHarrisCoefficientCharacterInternal` gives the internal direct sum
\[
W_{\mathbb C}=\bigoplus_\chi W_{\chi^{-1}},
\]
where \(\chi\) runs through the unit-valued complex characters of the
positive real scalars and \(W_{\chi^{-1}}\) is the corresponding inverse
character space in the archimedean stabilizer representation.

The published theorem `cmHarrisCoefficientCentralWeights` gives an internal
direct sum of integral weight spaces of the positive split scalars in the
Harris matrix chart. The character `cmHarrisScalarPowerCharacter m` sends a
positive scalar \(a\) to \(a^m\) in \(\mathbb C^\times\). The real
similitude chart sends the scalar point \(a\) to the Harris split central
scalar \(a\), and `cmHarrisRealCoefficientRep_realSimilitudesEquiv`
identifies the coefficient actions. Thus weight \(m\) contributes to the
summand indexed by \(\chi=(a\mapsto a^m)^{-1}\). The weight spaces span,
so the character spaces span as well. Their independence follows from
`HarishChandraPair.iSupIndep_characterVectors` and injectivity of character
inversion.

The decomposition uses the finite-dimensional algebraic coefficient system
of `HarrisTaylorCMCentralWeights` and the character spaces of
`SimilitudeAutomorphicCharacter`, in every rank of the Harris signature charts.
