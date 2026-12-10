# Uniformizer scalar ratios for two segment cuts

Let a segment have length \(m\), cuspidal rank \(d\), and centered
cuspidal scalar \(\omega\) at the chosen uniformizer. Its terminal
cut of length \(j\), with determinant twist of exponent \(s\), has
uniformizer scalar
\[
\omega^j (q^{-s-(m-j)/2})^{jd}.
\]
The terminal scalar adds the mean shift of the terminal entries to
the cuspidal twist. The uniformizer has absolute value \(q^{-1}\),
and its positive real absolute value fixes the logarithm branch for
the complex power. If the centered class has a unitarizable
representative, preservation of the norm from an invariant Hermitian
form on a nonzero vector gives \(|\omega|=1\).

For two segments of the same rank \(d\), the first reversed block
has size \(m'd\). The cut sum and positivity of \(d\) force the two
terminal lengths to be \(j\) and \(m'-j\), with
\(j\leq\min(m,m')\). Multiplying their uniformizer scalars gives
the open-cell scalar \((\omega')^{m'}(q^{-s'})^{m'd}\) times
\[
(\omega/\omega')^j
\bigl(q^{-(s-s'+(m+m')/2-j)}\bigr)^{jd}.
\]
`DiscretePairGeometricScalarRatioStatement` gives this identity
for minimal representatives whose two cuts have the specified
terminal lengths. The formula is a scalar computation for the
two-block pole problem in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.4(i), pp. 611–612.
