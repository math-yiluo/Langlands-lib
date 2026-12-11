# Squared spherical function with a Cartan length weight

The theorem `xiSquareWeightIntegrable` proves the weighted integrability on
the zero subgroup from Harish-Chandra, *Discrete series for semisimple Lie
groups II* (1966), Lemma 11, p. 16, in the form stated for arbitrary Iwasawa
coordinates and Haar measure.

The proof uses the polynomial upper bound for \(\Xi\) on the closed positive
chamber and the Cartan shell mass estimate with a common basis of positive
restricted roots. A shell indexed by \(j,l\) has
Cartan length between \(j\) and \(j+1\) and a positive-chamber representative
with \(\rho\) between \(l\) and \(l+1\). Compact bi-invariance brings both
\(\Xi\) and the length to this representative.

Write \(q\) for the degree in the bound for \(\Xi\) and \(m\) for the
dimension of the split subspace in the Lie algebra of the zero subgroup.
Squaring the upper bound gives \(e^{-2l}(j+1)^{2q}\) up to a constant.
The exponential cancels the \(e^{2l}\) in the shell mass. The weight
contributes at most \((j+1)^{-r}\), so each shell integral is bounded by
a constant times \((j+1)^{-3}\) for \(r\ge 2q+m+3\). At each \(j\), the
number of possible \(l\) is at most \(\lfloor D(j+1)\rfloor+1\), where
\(D\) is the linear bound from the mass estimate. The countable cover
therefore bounds the integral by a constant times the convergent
\(\sum_{j\geq 0}(j+1)^{-2}\).

The Cartan length and \(\Xi\) are continuous. The base of the real power
is strictly positive, so the weighted integrand is continuous and
nonnegative. Finiteness of its nonnegative integral gives integrability.
