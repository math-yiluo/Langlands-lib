# Discriminant-normalized Schwartz orbital integrals on a determinant window

`GeneralLinearSchwartzOrbitalBoundStatement` gives a uniform estimate for each
rational maximal torus \(T\) of \(G=\mathrm{GL}_n(F)\), where \(n>0\) and \(F\)
is a nonarchimedean local field of characteristic zero. With Haar measures on
\(G\) and \(T\) and a compatible measure on \(T\backslash G\), there exist
\(r,C\ge 0\) such that
\[
  |D(t)|^{1/2}\int_{T\backslash G}\Xi(x^{-1}tx)
    (1+\sigma(x^{-1}tx))^{-r}\,d\dot{x} \le C
\]
for every regular point \(t\) of \(T\) with
\(0\le \operatorname{ord}_F(\det t)<n\). Lean uses the lower Lebesgue integral
and embeds the finite real bound into `ENNReal`.

`rationalXi` averages the square root of the upper triangular modulus using
Haar probability measure on the standard integral compact. The proposition
accepts compactness and Iwasawa witnesses for those choices and evaluates the
function by the rational-point equivalence. `matrixHeight` is the natural
logarithm of the maximum of the entry norms of a matrix and its inverse, using
the residue-normalized absolute value. `WeylTorus.discriminantWeight` is the
absolute Weyl discriminant at the regular point, and `ordinaryOrbitMap` uses
left torus cosets and the conjugation \(x^{-1}tx\).

## Source

Clozel's Corollary 2 to Theorem 2 gives the normalized bound over all regular
points of a fixed Cartan. The proposition specializes it to the standard
spherical function for \(\mathrm{GL}_n\) and restricts the torus variable to a
determinant window. The change from the logarithm to base the residue
cardinality to the natural logarithm rescales the height by a positive
constant. This changes \((1+\sigma)^{-r}\) by a bounded factor for the same
nonnegative exponent. Rescaling either Haar measure rescales the compatible
quotient measure by a positive constant. The resulting bounded factors can
be absorbed into \(C\).

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group*, in Barker and Sally (eds.), *Harmonic Analysis on
Reductive Groups*, Progr. Math. 101, Birkhäuser (1991), §2, printed p. 102
(PDF p. 113) for the Schwartz weights, printed p. 105 (PDF p. 116) for the
discriminant, and Corollary 2 to Theorem 2, printed p. 106 (PDF p. 117).
Literature ID `provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`,
SHA-256 `c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.
