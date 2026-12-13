# Decay of square-integrable coefficients

`squareIntegrableCoefficientDecay` proves the order-zero estimates of
`SquareIntegrableCoefficientDecayStatement` for a linear real reductive group
of inner type. The function theorem for connected semisimple groups is
Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966), §33,
Lemma 65 and Corollary 1, p. 77. The proof here uses the growth and
integrability criteria of `CoefficientAsymptoticsStatement`, in the
positive-chamber normalization of Casselman and Miličić, *Asymptotic
behavior of matrix coefficients of admissible representations* (1982),
Theorems 7.1 and 7.5, pp. 898–899 and 903–906, as explained in the page
for that statement.

Apply `squareIntegrableCoefficientDecay_of_asymptotics` to the scalar
asymptotics theorem. The compact translates of
\(f(g)=\langle x,\pi(g)y\rangle\) span a finite-dimensional space because
the compact orbits of both vectors do and the action on the maximal compact
subgroup preserves the inner product. The smooth centre-finite vector \(y\)
and the agreement of the Lie algebra action with differentiation give
smoothness and centre finiteness of \(f\).

The proof uses the projection \(q:G\to{}^0G\) along the split component.
By `ZeroProjectionFiniteness`, \(f\circ q\) retains these finiteness
properties. Its split character is trivial and its restriction to
\({}^0G\) is unchanged. The given square integrability for the Borel Haar
measure on \({}^0G\) therefore gives strict negativity of the normalized
leading exponents on all noncentral closed-chamber rays.

`SquareIntegrableChamberDecay` uses the finitely many simple root directions
to obtain a uniform gap. The growth criterion bounds the function by a
polynomial times \(e^{-\rho(H)-\varepsilon\sum_i\alpha_i(H)}\) with
\(\varepsilon>0\). In the absence of positive roots the zero-group chamber
consists only of the origin and compactness supplies a bound directly.
`MinimalChamberWeights` realizes the given Iwasawa coordinates by a minimal
pair, bounds \(\Xi\) below by \(e^{-\rho(H)}\), and bounds the sum of
simple roots below by a positive multiple of Cartan length on the zero-group
chamber. The remaining exponential decay absorbs the polynomial and each
additional weight \((1+\sigma)^r\). This gives finiteness of the required
supremum without any extra condition on the action outside the maximal
compact subgroup.
