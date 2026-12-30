# Separating a place inside the height domain

This construction verifies the group identities of `SeparatedActions`
for the level coordinates used in the ordinary spectral comparison of
Arthur, *A stable trace formula I*, §3, pp. 38–39 and §6, pp. 88–89.
The issue is that isolating a coordinate of a point in the level group
can change its total height.

For a connected reductive group and a level containing all infinite
places, `central_lift` realizes any real height by a central tuple.
The proof uses the logarithm section from the maximal split central
torus. The positive point has trivial finite part, so restriction to the
level and reinsertion preserves it. Centrality descends to tuples by
restriction. Separately, `compact_le` shows that every local compact
subgroup has zero contribution to height, by applying the adelic compact
subgroup result to its single-place image.

For any family of representatives \(s(x)\), put
\(p(x,y)=s(x)y\), with \(y\) in the product of local height kernels.
Fix a place \(v\) and choose a central tuple \(c\) with height opposite
to the contribution of \(s(x)_v\). The left factor is
\[
 a(z)=\iota_v(s(x)_v z)c,
\]
where \(\iota_v\) is single-place insertion. It belongs to the level
and is continuous in \(z\). Take the right factor to be
\(b=a(1)^{-1}p(x,y[v:=1])\). For a compact element \(k\), `onlyAt`
constructs \(k_v'=\iota_v(k_v)\) in the compact level subgroup.
Centrality cancels the correction in \(a(z)kb\). Evaluation at the
selected place and away from it then gives
\[
 a(z) k b = k(k_v')^{-1}\,p(x,y[v:=z])\,k_v'.
\]
At \(k=1\) this gives the factorization itself. `separated` combines
these identities. No regularity in the parameter \(x\) is required.
