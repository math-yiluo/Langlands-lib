# Regular Cartan radial part of a central derivative

Let \(y\mapsto b\chi(y)\) be a translated abelian slice with complexified
tangent identification \(e\) onto the Cartan subalgebra. Suppose
\(\operatorname{Ad}(b)\) acts on a sorted Cartan weight basis by \(a_i\),
with eigenvalue \(1\) only for Cartan letters. Write \(\alpha_i\) for the
negative weights and let \(\rho\) be a linear form on the Cartan. The
normalization is the smooth germ of

\[
D(y)=\exp\bigl(\rho(e(1\otimes y))\bigr)
  \prod_{\alpha_i<0}\bigl(1-a_i\exp(\alpha_i(e(1\otimes y)))\bigr).
\]

`cartanRadialSymbol` applies the shifted Cartan projection to the antipode
of a central element \(z\) and transports each polynomial generator by
\(-e^{-1}\). The two Verma congruences identify its evaluation at
\(\nu\circ e\) with the highest-weight Verma scalar at \(\nu-\rho\).

For a smooth test function invariant under conjugacy near \(b\), let
\(Q(u)\) be the restriction of its right derivative by \(u\) to the slice
as a germ at zero. The theorem
`rightEnvelopingSliceEvaluation_center_mul_denominator` identifies the
value of \(D Q(z)\) at zero with the value of the constant-coefficient
operator of symbol `cartanRadialSymbol` on \(D Q(1)\) at zero.

Twisted trace reduction replaces \(z\) by one Cartan enveloping element
for both conjugation-invariant evaluations and the specialized Verma
traces. Cartan words become products of constant directional derivatives.
Since \(D(0)\ne0\), the differential product identity absorbs
multiplication by \(D^{-1}\) into a polynomial symbol at zero. On each
exponential germ with exponent \(\nu\circ e\), the reciprocal times the
exponential is the geometric exponential of highest weight
\(\nu-\rho\). Its directional word values agree with the corresponding
specialized Verma trace. The trace's central scalar identifies the
evaluation of the polynomial at every exponent, which determines the
polynomial.

This derives the smooth group-slice identity from the Verma word
calculation in `CartanVermaRadial` and the differential product identity
in `SymmetricGermDifferential`. The normalized constant-coefficient
equations are the group analogue of the Lie-algebra equations used in
Harish-Chandra, *Discrete Series for Semisimple Lie Groups I* (1965),
§12, Lemma 24.
