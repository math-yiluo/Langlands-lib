# Finite-level slices of a compact product quotient

Let \(G\) and \(A\) be topological groups, \(\Gamma\) a subgroup of \(G\times A\)
and \(K\) an open subgroup of \(A\). For \(b\in A\), `finiteLevelSlice` is the part of
\(\Gamma\backslash(G\times A)\) represented by \(G\times bK\). The representative
map \(G\times K\to\Gamma\backslash(G\times A)\) has open image. The preimage of
this image is saturated under right multiplication by \(G\times K\), whose
coset space is discrete. This proves that the slice is clopen.

The subgroup `finiteLevelRealSubgroup` is the projection to \(G\) of
\((1,b)^{-1}\Gamma(1,b)\cap(G\times K)\). If \(G\) and \(A\) are \(T_1\) and
\(\Gamma\) is discrete, then \(\Gamma\) is closed. Its conjugate intersects
\(G\times K\) in a closed discrete subgroup there. Removing the points
projecting to \(1\) leaves a closed set in \(G\times K\). When \(K\) is
compact, its projection to \(G\) is closed and isolates \(1\) in the
projected subgroup.

`finiteLevelProjection` sends the point represented by \((g,bk)\) to the class
of \(g\) in the quotient by `finiteLevelRealSubgroup`. If \((g,bk)\) and
\((g',bk')\) represent the same point, then \((g'g^{-1},k'k^{-1})\) belongs
to \((1,b)^{-1}\Gamma(1,b)\cap(G\times K)\). Thus \(g'g^{-1}\) belongs to
the projected subgroup, which gives well-definedness. The projection is an
open quotient map by comparison with
the representative maps on \(G\times K\) and \(G\). Compactness of the product
quotient then gives compactness of the real quotient as a continuous image of
the closed slice. These facts give the topology of the real components of an
adelic quotient at finite level.
