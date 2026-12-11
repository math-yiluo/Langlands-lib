# Cycle coordinates for a generating power of a cyclic algebra

Let \(E\) be a cyclic \(F\)-algebra of degree \(l\) with generator \(\sigma\)
(`IsCyclicAlgebra σ l`: \(E\) is finite, reduced, of dimension \(l\) over \(F\),
\(\sigma\) has order \(l\) and fixed algebra \(F\)), and let \(\iota:E\to L\) be a
surjective \(F\)-algebra map onto a field. The module
`Langlands.BaseChange.CyclicAlgebraFieldCoordinates` splits \(E\) into coordinates
\(x\mapsto(\iota(\sigma^i x))_{0\le i\le m}\) on which \(\sigma\) acts as a shift
whose last coordinate wraps around through an automorphism \(\psi\) of \(L\)
(`exists_cyclicCoordinates`). This file compares those coordinates with the ones
attached to the generator \(\sigma^j\) for \(j\) prime to \(l\): they have the same
number of coordinates, and the wrap becomes \(\psi^j\).

This is used to choose, among the generators of a cyclic unramified algebra, one
whose wrap automorphism is the Frobenius of \(L\): in the base change of
R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math.
60 (1986), §§1 and 4, the generator of the Galois group must act through the
Frobenius after extension of scalars to the completed maximal unramified extension.

## Statements

- `IsCyclicAlgebra.pow_of_coprime`: if \(\sigma\) generates the cyclic algebra
  \(E\) of degree \(l\) and \(\gcd(j,l)=1\), then \(\sigma^j\) generates it as well.
- `apply_pow_mul_of_wrap`: if \(\iota\circ\sigma^N=\psi\circ\iota\), then
  \(\iota\circ\sigma^{Nq}=\psi^q\circ\iota\) for every \(q\).
- `exists_cyclicCoordinates_pow`: given an \(F\)-algebra isomorphism
  \(c:E\cong L^{m+1}\) with \(c(x)_i=\iota(\sigma^i x)\) and
  \(c(\sigma x)_m=\psi(c(x)_0)\), and \(j\) prime to \(l\), there is an
  \(F\)-algebra isomorphism \(c':E\cong L^{m+1}\), with the same \(m\), such that
  \(c'(x)_i=\iota(\sigma^{ji}x)\), \(c'(\sigma^j x)_i=c'(x)_{i+1}\) for \(i<m\), and
  \(c'(\sigma^j x)_m=\psi^j(c'(x)_0)\).

## Proofs

For `IsCyclicAlgebra.pow_of_coprime`, finiteness, dimension and reducedness do not
depend on the generator; the order of \(\sigma^j\) is \(l/\gcd(j,l)=l\)
(`Nat.Coprime.orderOf_pow`); and an element fixed by \(\sigma^j\) is fixed by
\((\sigma^j)^b=\sigma\), where \(b\) is given by
`exists_pow_eq_self_of_coprime`, so it lies in \(F\).

`apply_pow_mul_of_wrap` is an induction on \(q\).

For `exists_cyclicCoordinates_pow`, the hypotheses on \(c\) give
\(\iota\circ\sigma^{m+1}=\psi\circ\iota\). Applying `exists_cyclicCoordinates` to
the generator \(\sigma^j\) gives coordinates \(c':E\cong L^{m'+1}\) with the shift
property and some wrap \(\tau\). Comparing dimensions over \(F\),
\(\dim E=(m+1)\dim L=(m'+1)\dim L\) with \(\dim L>0\) (\(L\) is finite over \(F\) as
a quotient of \(E\)), so \(m'=m\). The wrap of \(c'\) reads
\(\iota\circ(\sigma^j)^{m+1}=\tau\circ\iota\), while `apply_pow_mul_of_wrap` with
\(N=m+1\), \(q=j\) gives \(\iota\circ\sigma^{(m+1)j}=\psi^j\circ\iota\); since
\(\iota\) is surjective, \(\tau=\psi^j\).
