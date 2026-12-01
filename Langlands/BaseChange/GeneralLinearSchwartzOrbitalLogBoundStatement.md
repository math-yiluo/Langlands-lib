# Discriminant-normalized Schwartz orbital integrals with a logarithmic loss

`GeneralLinearSchwartzOrbitalLogBoundStatement` is a weakening of
`GeneralLinearSchwartzOrbitalBoundStatement` that allows a polynomial loss in
the logarithm of the discriminant. Let \(F\) be a nonarchimedean local field of
characteristic zero, \(n>0\), \(G=\mathrm{GL}_n(F)\) and \(T\) a rational
maximal torus of \(G\). Fix Haar measures on \(G\) and \(T\) and a compatible
measure on \(T\backslash G\). The proposition asserts that there exist
\(r,C\ge 0\) and \(N\in\mathbb N\) such that
\[
  |D(t)|^{1/2}\int_{T\backslash G}\Xi(x^{-1}tx)
    (1+\sigma(x^{-1}tx))^{-r}\,d\dot{x}
  \le C\,\bigl(1+|\log |D(t)||\bigr)^N
\]
for every regular point \(t\) of \(T\) with
\(0\le \operatorname{ord}_F(\det t)<n\). Lean uses the lower Lebesgue integral
and embeds the finite real bound into `ENNReal`. The functions `rationalXi`,
`matrixHeight`, `WeylTorus.discriminantWeight` and `ordinaryOrbitMap`, and the
compactness and Iwasawa witnesses, are those of
`GeneralLinearSchwartzOrbitalBoundStatement`. The logarithm is the natural
logarithm of the absolute Weyl discriminant.

The theorem `generalLinearSchwartzOrbitalLogBound_of_orbitalBound` proves that
the uniform bound `GeneralLinearSchwartzOrbitalBoundStatement` implies this
proposition. Its proof takes the same \(r\) and \(C\) and the exponent
\(N=0\), for which the right side is \(C\).

## Source

Clozel's Corollary 2 to Theorem 2 gives the normalized bound with no
logarithmic factor; the proposition is the weakening with an allowed factor
\((1+|\log|D(t)||)^N\), stated in the specialization of
`GeneralLinearSchwartzOrbitalBoundStatement`. For every \(\delta>0\) the
factor \((1+|\log|D(t)||)^N\) is at most a constant times
\(|D(t)|^{-\delta}\) on the set where \(|D(t)|\le 1\), so the loss does not
affect integrability arguments over the torus that have a margin in the power
of \(|D(t)|\).

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group*, in Barker and Sally (eds.), *Harmonic Analysis on
Reductive Groups*, Progr. Math. 101, Birkhäuser (1991), §2, printed p. 102
(PDF p. 113) for the Schwartz weights, printed p. 105 (PDF p. 116) for the
discriminant, and Corollary 2 to Theorem 2, printed p. 106 (PDF p. 117).
Literature ID `provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`,
SHA-256 `c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.
