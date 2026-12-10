# DiscreteSeriesCoefficientDecayReductionStatement

`Langlands.RealReductive.DiscreteSeriesCoefficientDecayReductionStatement R`
is the implication

\[
  \text{S6.1}\ \Longrightarrow\ \text{(Schwartz estimate for square-integrable coefficients)}
  \ \Longrightarrow\ \text{S6.7}
\]

for a linear real reductive group `R` with a measurable structure on
\(^{0}G\) (`R.zeroGroup`) that is Borel:

- `DiscreteSeriesExistenceStatement R` (S6.1 of the design note
  `notes/representation/real-reductive-groups-design.md`), whose second part
  gives every irreducible discrete series with a continuous scalar
  \(A_G\)-action a Harish-Chandra module `(ρ, dπ)` with an infinitesimal
  character;
- `SquareIntegrableCoefficientDecayStatement R`, Harish-Chandra's
  Schwartz estimate for square-integrable coefficients that are
  \(K\)-finite on both sides and \(Z(\mathfrak g_{\mathbb C})\)-finite
  (Harish-Chandra 1966, §33, Lemma 65 and Corollary 1, p. 77);
- `DiscreteSeriesCoefficientDecayStatement R` (S6.7), the order-zero
  Schwartz estimates on \(^{0}G\) for the \(K\)-finite coefficients of an
  irreducible discrete series with a continuous scalar \(A_G\)-action.

All three are stated at the same universe levels, so that the
representations quantified over in S6.7 are those of the two inputs.
The module states the implication and does not prove it.

## Origin

This is the proof of S6.7 that the design note gives: a \(K\)-finite
coefficient of a discrete series is \(Z(\mathfrak g_{\mathbb C})\)-finite
because \(\pi\) has an infinitesimal character (S6.1) and lies in
\(L^2(^{0}G)\) by the definition of the discrete series, so Harish-Chandra's
Corollary 1 of Lemma 65 applies. The statement separates this argument,
which uses only the Library's definitions, from the two inputs.
