# Character averaging on the determinant window

`windowCharacterPairing` multiplies a character function by the restriction of
`ellipticTestCoefficient` to a window, extended by zero. The character is used
on the whole window, including its nonelliptic part.

The averaging argument adapts `Langlands.BaseChange.CoefficientCharacterAveraging`
to integration on the group. Suppose a compact open subgroup fixes the coefficient
vector and preserves the window by right translation. The character identity on a
translate of its normalized indicator expresses the compressed trace as an
average. Both the coefficient and the window indicator can move inside this
average. For an integrable pairing, the measure-preserving change of variables
$(k,g)\mapsto(k,gk)$ gives product integrability. Fubini, right invariance and
the unit mass of the indicator then give `integral_windowCharacterPairing_eq_trace`.

On the cover choose the compact open subgroup in the kernel of determinant order.
For irreducible square-integrable representations with the same unitary central
character, normalize the coefficient by its formal degree and a vector and
functional pairing to one. Assuming the restricted Haar measure projects to the
specified central quotient measure and the pairing is integrable,
`integral_kpWindowCharacterPairing` deduces from `integral_windowTracePairing`
that the integral is one for equivalent representations and zero otherwise.
