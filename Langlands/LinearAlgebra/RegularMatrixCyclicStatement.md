# Regular square matrices are the cyclic ones

For a square matrix $A$ of size $n$ over a field $k$, the centralizer
$\{X : XA = AX\}$ always has dimension at least $n$. The element $A$ of the Lie
algebra $\mathfrak{gl}_n$ is called regular when equality holds; this is the
notion of regularity used by Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS 111 (2010), for instance for the regular part of the
affine Springer fibre in §3.6.1, printed p. 46.

## Statement

`Langlands.RegularMatrixCyclicStatement` asserts that for every field $k$, every
$n$ and every $A\in M_n(k)$, the subalgebra `Subalgebra.centralizer k {A}` has
dimension $n$ over $k$ if and only if `HasCyclicMatrixVector A`, the predicate of
`Langlands.LinearAlgebra.CyclicMatrixTranspose`: some vector $v$ makes the
matrix with columns $v, Av, \ldots, A^{n-1}v$ invertible. There is no
hypothesis on $k$: it may be finite and of any characteristic.

## Mathematical justification

Regard $k^n$ as a module over $k[x]$ with $x$ acting by $A$; the centralizer of
$A$ is its endomorphism algebra. If $A$ has a cyclic vector then
$k^n\cong k[x]/(\chi_A)$, whose endomorphism algebra is $k[x]/(\chi_A)$ itself,
of dimension $n$. In general, the structure theorem over the principal ideal
domain $k[x]$ gives $k^n\cong\bigoplus_i k[x]/(f_i)$, and the endomorphism
algebra has dimension $\sum_{i,j}\deg\gcd(f_i,f_j)$. The diagonal terms already
sum to $n$, so dimension $n$ forces the $f_i$ to be pairwise coprime. Then the
Chinese remainder theorem makes $k^n$ cyclic.
