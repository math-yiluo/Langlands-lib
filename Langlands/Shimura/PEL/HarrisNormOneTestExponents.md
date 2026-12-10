# Exponents detected by translated smooth tests

`HarrisNormOneTestExponentsStatement` assumes a family \(F_t\) on the Harris
norm-one group whose integrals against each smooth compactly supported test
decay as \(O(e^{-s t})\) for every \(0<s<\beta\), with \(\beta>0\). A profile
on a positive ray and an open phase domain has a finite exponential-polynomial
expansion in the ray variable, with continuous phase coefficients and
distinct exponent-degree pairs. Near each phase the statement assumes a
local comparison on \(F_t\)'s domain. It consists of a joint shift tending to
zero in time and to that phase, and an eventual identity expressing the
shifted profile as \(e^{\beta t}b(t,y)F_t(y)\), where \(b(t,y)\) has a nonzero
joint limit. Then the coefficient of every split exponent with positive real
part vanishes throughout the phase domain.

The proof applies `leadingExponentialPolynomial` to a purported positive
exponent with a nonzero coefficient. Let \(\alpha>0\) and \(k\) be the real
exponential rate and polynomial degree selected by that lemma. Its joint
limit survives the local shifts and division by the limiting factor. With
\(\epsilon=\min(\alpha/2,\beta/2)\), the family \(e^{(\beta-\epsilon)t}F_t\)
has uniformly bounded integrals against each fixed test. The surviving limit
for this family has scale \(t^{-k}e^{-(\alpha-\epsilon)t}\), which tends to
zero. This contradicts `harrisNormOneLocalTestDecay`.
