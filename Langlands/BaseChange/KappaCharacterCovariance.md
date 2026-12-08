# Conjugation of scalar-twisted local characters

Let \(\rho\) be an admissible representation of a totally disconnected,
locally compact Hausdorff group, and let \(A\) satisfy
\(\rho(x)A=\chi(x)A\rho(x)\) for a character
\(\chi:G\to\mathbf C^\times\).
`kappaCharacterCovariance` sends a given local value \(c\) at \(g\) to
\(\chi(x)^{-1}c\) at \(xgx^{-1}\). If some \(x\) commutes with \(g\) and
\(\chi(x)\ne 1\), the local value at \(g\) is zero.
Taking \(x=g\) gives vanishing at points outside \(\ker\chi\) which admit
a local value.

The proof applies `integratedAction_twistedConjugation` to the identity
automorphism and evaluates the resulting operator on \(Av\).
Moving \(\rho(x)\) past \(A\) gives the scalar \(\chi(x)\).
The remaining operator is conjugate to \(\rho(f)A\), whose finite rank
trace is unchanged by conjugation. Thus the pullback of a test by
\(y\mapsto xyx^{-1}\) multiplies the twisted distribution by the
product of the modular factor and \(\chi(x)\).

A test supported in the conjugated neighborhood pulls back to one in
the original neighborhood. Its Haar integral transforms by the same
modular factor, which is positive and cancels in the local value
identity. Dividing by \(\chi(x)\) gives the value at \(xgx^{-1}\).
For a centralizing \(x\), uniqueness gives \(c=\chi(x)^{-1}c\), so
\(c=0\) when the scalar is different from \(1\).

This derives the covariance and centralizer vanishing identities in
Henniart and Herb, *Automorphic induction for GL(n) (over local
non-Archimedean fields)*, §3.9, p. 143, for points with a supplied local
value.
