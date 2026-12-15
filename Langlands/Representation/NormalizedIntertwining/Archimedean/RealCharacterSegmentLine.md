# Real centered character segments and their diagonal derivatives

`realCharacterSegmentLine` proves `RealCharacterSegmentLine`. It concerns a centered segment of length $k+1$ built from a unitary real character with datum $d$. Its quotient has a one-dimensional compact-finite space. In the ordinary basis each diagonal matrix unit acts by the exponent of $d$.

The input is the real part of `centeredSegmentCharacterEvaluation`. It identifies each vector $v$ as the function $g \mapsto d(\det g)v(1)$. Hence evaluation at the identity is injective. Irreducibility supplies a nonzero vector. Scaling this vector proves surjectivity onto the complex numbers.

For the identity pairing the two change-of-basis coefficients sum to one, so `standardDiagonalDirection` identifies the complexified direction with the real diagonal matrix unit $E_{ii}$. The determinant of $\exp(tE_{ii})$ is $e^t$. It is positive, so the parity factor disappears and the character on this curve is $\exp(t\,d.\mathrm{exponent})$. Using `rightDerivative_eq_deriv` at the identity and differentiating gives the required scalar action after applying the injective evaluation map. The auxiliary size equality transports the evaluation result from $(k+1)\cdot 1$ to $k+1$.

`RealDiscreteSegmentLinesReduction` is the resulting conditional form of the discrete series point assertions in Mœglin–Waldspurger, Lemma I.8(ii), pp. 634–638. Its proof `realDiscreteSegmentLinesReduction` supplies the character case to `realIndividualSegmentReduction`. The original and raised line realizations for segments built from real rank-two discrete series remain hypotheses in `RealDiscreteSegmentLines`.
