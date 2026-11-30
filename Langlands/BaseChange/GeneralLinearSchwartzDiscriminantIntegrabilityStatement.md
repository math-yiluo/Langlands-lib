# Discriminant-weighted Schwartz majorant for `GL_n`

`GeneralLinearSchwartzDiscriminantIntegrabilityStatement` states that for
every positive rank \(n\) and every nonarchimedean local field \(F\) of
characteristic zero, there is a real \(r\) for which
\[
  g\longmapsto |D(g)|^{-1/2}\,\Xi(g)\,(1+\sigma(g))^{-r}
\]
is integrable on \(0\le \operatorname{ord}_F(\det g)<n\) for any Borel Haar
measure on \(\mathrm{GL}_n(F)\). The Lean inverse of the square root is
zero at a zero of \(D\).

The equivalence `GeneralLinear.rationalPointsContinuousMulEquiv` identifies
the matrix group with the points of the general linear group scheme.
`rationalXi` there uses the Haar probability measure on the standard integral
compact and the upper triangular minimal parabolic, selected by
`GL.upperCocharacter`. The statement takes the compactness and Iwasawa
witnesses for this subgroup as arguments. `rationalHeight` for the identity
matrix representation is the logarithm of the maximum of the entry norms
of \(g\) and \(g^{-1}\), with the absolute value normalized by residue cardinality.

## Source

Clozel takes \(\Xi(g)(1+\sigma(g))^{-N}\) as a positive majorant and gives the
integral of its product with \(|D(g)|^{-1/2}\) in Corollary 3 to Theorem 2.
The assertion here specializes the group, weights, and discriminant to
\(\mathrm{GL}_n(F)\) and restricts that integral to the determinant window.
The real exponent can be taken to be the nonnegative exponent of the
corollary.

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group*, in Barker and Sally (eds.), *Harmonic Analysis on
Reductive Groups*, Progr. Math. 101, Birkhäuser (1991), §2, printed pp. 102
and 106 (PDF pp. 113 and 117). Literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`,
SHA-256 `c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.
