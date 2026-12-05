# The transfer sign under Howe factorization

Let \(K/F\) be a finite extension of \(p\)-adic fields and \(E/F\) an
unramified cyclic subextension of degree \(r\). Suppose a generator
\(\gamma\) of \(K/F\) is written \(\gamma=\delta a\), where \(a\) is a
principal unit and \(\delta^N\) lies in \(F\) for an integer \(N\) that is
a unit in the integers of \(F\). Put \(D=F(\delta)\), \(M=ED\),
\(m=[K:E]\), and \(d=\operatorname{ord}_D(\delta)\).

For regular multiplication matrices of \(\gamma\) over \(E\) and \(a\)
over \(M\), `howeFactorizationTransferSign` proves that the Henniart–Herb
second factor for \(\gamma\) over \(E/F\) equals the second factor for \(a\)
over \(M/D\) multiplied by \((-1)^{(r-1)md}\). Regularity here refers to
the restrictions of scalars to \(F\) and \(D\), respectively. The two
cyclic generators can be chosen independently. The normalizing
characters have the respective norm images as kernels, and each
auxiliary scalar is a unit with the stated generator eigenvalue.

The proof applies `cyclicInductionSign` to the two extensions. If \(r\)
is odd, \([M:D]\) is an odd divisor of \(r\) and both second factors are
one. If \(r\) is even, the factor over \(E/F\) is given by the parity of
the resultant order for the half-power of the coefficient generator.
When \([M:D]\) is odd this involution moves an element of \(E\cap D\),
so the resultant parity is \(md\). When \([M:D]\) is even, the involution
lifts, and uniqueness of an order-two element in a finite cyclic group
identifies the lift with the half-power of the generator of \(M/D\).
The residue degree of \(M/E\) is then odd. Resultant parity over \(E\)
is \(md\) plus the order over \(M\) of the norm of the conjugated
minimal-polynomial evaluation. The norm formula identifies that term
with the order of the residual resultant. In both even cases
\((r-1)md\) and \(md\) have the same parity.

This proves the sign comparison of [Waldspurger (1991), §VII.3(ii),
pp. 888–889](https://doi.org/10.4153/CJM-1991-049-5) for the factor of
Henniart–Herb, *Automorphic induction for GL(n)* (1995), §3.3, p. 140,
with the unit normalization of §7.8, pp. 169–170.
