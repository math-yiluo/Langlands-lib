# Reflection symmetry of packet evaluation exponents

`HasDatumPacketEvaluation.reflection` proves that an exponential obtained by
pairing one fixed vector with all translates of a projected packet has
exponents stable as a multiset under $s_i\mapsto-\overline{s_i}$.
The proof derives the hypothesis of `HasPairedHeightBound.reflection` from
the compactly averaged Gram formula of `GeneralLinearResidualDatumGramAverage`.

For a finite sum $V=\sum_y c_y v(y)$ write $g$ for the same combination
of height characters. A Weyl term has an integrable complex kernel $K$,
a permutation $\tau$ and parameter $z=u+ix$. Expanding the inner product
and passing the finite sums through the integral gives the integrand

$$\overline{K(x)}\,\overline{g(z)}\,g(z^*\circ\tau),
\qquad z^*_j=-\overline{z_j}.$$

Indeed `weylHeightTest_conj` computes the two height factors. Each
individual test has constant modulus as $x$ varies by
`norm_weylHeightTest_eq`, justifying the integration. The real parts of
$z$ are bounded by $\|u\|$, so a bound $B$ on the products in the
paired estimate gives a bound $B\int |K|$ for this contribution.

`DatumGramContour.averagedKernelMass` is the sum of $\int |K_i|$ over
all Weyl indices on this fixed plane, using additive Haar measure on
the centre space. The initial integrability hypothesis ensures that
these integrals are finite.

`DatumGramContour.pairedHeightBound` sums the estimates and applies
Cauchy–Schwarz to $g(s)=\langle w,V\rangle$. For an overall scalar $k$
in the Gram formula, one may take the positive constant
$1+\|w\|^2 |k|\sum_i\int |K_i|$. The packet application uses
`exists_initialPairing`, chooses a regular plane with integrable initial
kernel and transfers its pairing to the averaged kernel. Only the
initial contour enters the argument.
