# Transport of the orientation line

`Langlands.Aubert.Twisted.orientationTransport` proves
`OrientationTransportStatement` of [Orientation](Orientation.md).
Let \(a\) permute the finite ordered set of simple roots. Write \(as\) for
the image of a set \(s\) of removed roots. Since \(a\) is a bijection, it
preserves the full set and takes differences to differences. In particular
it transports the complement of \(J\) to the complement of \(aJ\), and
\(s\setminus\{i\}\) to \(as\setminus\{a(i)\}\). Lean uses `map_sdiff`,
`map_univ_equiv` and `map_erase` for these identifications.

## The sign at a cut

For a condition \(P\), put \([P]=1\) if it holds and \(0\) otherwise. Define
\[
 b(j,i)=(-1)^{[j<i]},\qquad
 f(x,y)=(-1)^{[x<y\,\land\,a(y)<a(x)]}.
\]
In the decreasing basis, appending \(e_i\) on the right crosses each
smaller root once. Thus `CutComplex.sign` is
\(c_s(i)=\prod_{j\in s}b(j,i)\). Similarly `orientationSign` is
\(\lambda_s(a)=\prod_{x,y\in s} f(x,y)\). Lean rewrites each power of
\(-1\) as a constant product over the defining filtered set, then restores
the omitted factors as ones.

For \(i\in s\), `separate_row_column` removes the row and column indexed
by \(i\) from the double product. As \(f(i,i)=1\), their intersection may
be counted twice. This gives
\[
 \lambda_s(a)=\lambda_{s\setminus\{i\}}(a)
    \prod_{j\in s} f(j,i) f(i,j).
\]
The product \(f(j,i) f(i,j)\) is negative exactly when the order of
\(j,i\) reverses. In that case the two insertion factors have opposite
signs. Otherwise they agree, including when \(j=i\). The lemma
`incident_factors` checks the resulting identity
\(f(j,i)f(i,j)b(j,i)=b(a(j),a(i))\) by comparing both orders.
Multiplying over \(j\) and reindexing by \(a\) proves `orientationSign_mul_sign`,
\[
 \lambda_s(a)c_s(i)=c_{as}(a(i))\lambda_{s\setminus\{i\}}(a).
\]
The maps `orientationMap` and `orientationInsert` act by multiplication
by these scalars. Associativity therefore gives the equality of the two
composites on every input coordinate.

## Applying the twist twice

Suppose \(a^2=1\). Reindexing the double product for \(\lambda_{as}(a)\)
by \((x,y)\mapsto(a(x),a(y))\) changes its inversion test to
\(a(x)<a(y)\land y<x\). This is the test for \(f(y,x)\), so exchanging
the two products yields \(\lambda_{as}(a)=\lambda_s(a)\). The square of
any power of \(-1\) is one. Hence `orientationSign_square` gives
\(\lambda_{as}(a)\lambda_s(a)=1\), and twice transporting any coordinate
returns it unchanged. This argument also applies when the cut is empty
or when \(as\ne s\).
