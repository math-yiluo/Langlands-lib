# The complex character of a real parameter

For a real torus \(T\) write \(P=T_\Omega(\Omega)\), where
\(\Omega=\overline{\mathbb R}\) carries its module topology over \(\mathbb R\).
Write \(Y=X_*(T_\Omega)\), \(g\) for conjugation on \(P\), \(\sigma\) for
the image of \(j\) in the Galois group, \(N(y)=y g(y)\), and \(e(v)=v(-1)\).
Let \(z\) be a continuous Weil cocycle with values in the analytic dual,
with restriction \(b\) to complex units and \(d=z(j)\).

`realComplexUnits` identifies \(\Omega^\times\) topologically with
\(\mathbb C^\times\) through the inverse of `realClosureEquiv`. The
identification carries the action of \(\sigma\) to complex conjugation.
`realSplitRestriction` transports \(b\) along this identification. Applying
`trivialCorrespondence` gives the continuous character
\(\beta=\texttt{realNormCharacter}(z)\) of \(P\) with

\[
  \beta(v(u))=b(\texttt{realComplexUnits}(u))(v).
\]

This assignment is multiplicative in \(z\). Equality of two such characters
is equivalent to equality of the restrictions by injectivity of the split
correspondence. `realNormCharacter_unitary_iff` shows that \(\beta\) is
unitary exactly when \(z\) is bounded, by combining the split criterion
with the two-component boundedness test of `RealCocycles`.

## Compatibility with signs

On each cocharacter the conjugation and square relations at \(j\) give
\(\beta(g(y))=\beta(y)\) and \(\beta(e(v))=d(v+\sigma v)\).
The first identity extends to all points by the split product decomposition.

If \(N(y)=1\), take \(w^2=y\) by extracting square roots in split
coordinates. Then \(N(w)^2=1\). By `realNorm_anti_sign` we have
\(N(w)=e(m)\) for an anti-invariant \(m\). Therefore
\(\beta(y)=\beta(w)^2=\beta(N(w))=d(m+\sigma m)=1\).
This proves `realNormCharacter_ker`.

Finally suppose \(N(y)=e(v)\) and \(v\) is fixed. By `realSign_norm_lift`
write \(v=a+\sigma a\). Then \(y/e(a)\) lies in the norm kernel, so
\(\beta(y)=\beta(e(a))=d(v)\). This is `realNormCharacter_of_sign`.
The argument derives the compatibility from the split correspondence,
the real Weil group relations and the integral lattice calculations in
`Langlands.Endoscopy.TorusLLC.RealSigns`.
