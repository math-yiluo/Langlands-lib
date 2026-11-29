# Triple products in cyclic quintic extensions

Let \(L/k\) be a Galois extension of degree five and let \(\sigma\) be a
nonidentity automorphism. `CyclicQuinticTripleProductStatement` asserts
that if every element of \(k\) has a cube root then every \(q\in L\)
is \(t\sigma(t)\sigma^2(t)\) for some \(t\in L\).

For \(q\ne 0\), put \(P=\prod_{i=0}^4\sigma^i(q)\). Rotating the factors
leaves \(P\) fixed under \(\sigma\), and \(\sigma\) generates the entire
Galois group. Thus \(P\) is a nonzero element of \(k\). Take \(r\in k\)
with \(r^3=P^{-1}\) and set \(t=rq\sigma^3(q)\). The triple product is
\(r^3qP=q\). For \(q=0\) take \(t=0\).

Let \(k\) have characteristic zero and let \(\Omega/k\) be an
algebraically closed normal extension. On the solvable
\(\{2,3\}\)-compositum in \(\Omega\),
`solvableTwoThreeClosure_exists_pow_eq` proves surjectivity of every
power map of exponent \(1\le n\le4\) by splitting \(X^n-a\). This also
supplies the square roots in `QuadraticFormCommonZeroStatement`.

The triple product calculation implements the choice of scalar in the
proof of Proposition 6.24 of Platonov and Rapinchuk, *Algebraic Groups
and Number Theory* (1994), §6.8, printed p. 393. With the source's
definitions of \(z\) and \(s\), the final expansion is
\(z+s\,t\sigma(t)\sigma^2(t)\). The choice \(q=-z/s\) makes this
zero when \(t\sigma(t)\sigma^2(t)=q\). The required cube is
\(r^3=N_{L/k}(q)^{-1}\). These identities correct the sign and the
radical in the printed calculation.
