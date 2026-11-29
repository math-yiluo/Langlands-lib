# Spectral dependence of the adelic character differential

Module `Langlands.Global.AdelicParameterCharacterDifferential`.
`adelicParameterCharacterDifferential` proves
`AdelicParameterCharacterDifferentialStatement`.

For a group-scheme morphism \(l\colon M\to P\) with \(M\) connected reductive, take the
character \(\chi_\lambda(m)=\exp\langle\lambda,H_P(l(m,1))\rangle\) of the infinite
adelic points of \(M\). The complex-linear extension of its identity derivative
depends complex linearly on \(\lambda\).

The curve lemma `plotSmoothCharacterDifferential_leviParameterCharacter_curve`
computes the differential on a pure tensor \(w\otimes X\) when \(X\) is the initial
tangent of a smooth one-parameter subgroup \(c\). On this subgroup the character
logarithm at time \(t\) equals \(t\) times its value at time \(1\), by
`characterLog_of_smoothOneParameter` and naturality under \(l\). The parameter
character on the curve is therefore
\(\exp(t\langle\lambda,H_P(l(c(1),1))\rangle)\). Differentiating at zero and applying
the manifold chain rule gives
\(d\chi_\lambda(w\otimes X)=w\langle\lambda,H_P(l(c(1),1))\rangle\).

Every real tangent \(X\) of the connected reductive group has such a curve by the
closed linear realization and `exists_smoothOneParameter`. The curve formula is
complex linear in the parameter. Tensor induction extends additivity and scalar
compatibility to all complexified directions.

The differential controls the shift of the enveloping centre for a parameter twist.
Its spectral linearity makes the coefficients of the polynomial annihilator
holomorphic in the argument for Delorme, *On the spectral theorem of Langlands*
(2023), §4, (4.6).
