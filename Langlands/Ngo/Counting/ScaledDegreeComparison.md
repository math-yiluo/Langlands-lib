# Comparison of degree masses with exponential factors

`ScaledDegreeComparisonStatement` extends the comparison in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Corollary 8.1.14,
pp. 140–141. In the application on p. 163 (§8.6.8) the factor on the
right in degree \(n\) is \(q^{rn}\). Taking \(b=1\) and \(b'=q^r\)
gives this factor for a natural exponent \(r\).

Use the hypotheses of `FiniteQuotientComparisonStatement`. Over a finite
field \(k\) consider two actions of commutative group schemes on schemes,
all locally of finite type. Each geometric component group is finitely
generated, the geometric stabilizers are quasi-compact and each action
admits a discrete torsion-free lattice with represented finite type fppf
quotients of both the group and the space.

Both groupoids `DegreeTwists` are finite in every positive degree. Take
finite-order characters on the geometric groups, invariant under geometric
Frobenius \(\sigma\), with values in the units of a common characteristic
zero field \(K\). Write \(A_n,A'_n\) for their `degreeMass` values. For
example, with \(c\) the projection to components, the first value is
\[
 A_n=|(\ker c)^{\sigma^n}|
 \sum_{[(x,p)],\,p\sigma^n x=x}
 \frac{\chi(p)}{|\operatorname{Aut}(x,p)|}.
\]
For arbitrary \(b,b'\in\mathbb N\), the assertion is that
\[
 b^n A_n=(b')^n A'_n
\]
in all sufficiently large degrees implies the same equality for every
positive degree. Zero bases are allowed.

The extension to two factors follows from the prime congruences used in
`LatticeComparisonProof`. For fixed \(n>0\), after applying a rational
linear functional, one can clear a fixed denominator for the differences
between degrees \(np\) and \(n\) along a progression of primes \(p\).
Also clear the denominator of the value in degree \(n\). Then
\(b^{np}\equiv b^n\bmod p\) preserves the congruence for the scaled
sequence. This argument applies to both sides independently.
