# Coordinates for a finite fundamental cocycle

Let \(N\) be an open normal subgroup of the absolute Galois group, and let
\(L/F\) be finite Galois of degree \([\Gamma:N]\) in the separable closure
\(K\). `FundamentalCoordinate` records a normalized Tate cocycle \(a\) over
\(L\) and a locally constant function \(t\) on the extension which restricts
to the projection \(x\mapsto x_N\) on the pro-torus. Its multiplication law is
\[
t(vw)=t(v)\,\sigma(t(w))\,a(\bar\sigma,\bar\tau)
\]
where \(\sigma,\tau\) are the projections of \(v,w\), and bars denote
restriction to \(L\). This packages the factor set calculation used to pass
between a cocycle on the extension and a cochain on the Galois group.

`exists_of_distinguished` assumes that the kernel inclusion is a topological
embedding. Choose a normalized representative of the finite fundamental
class. Its inflation and the given projected factor set have the same
local invariant, hence differ by the coboundary of a locally constant
cochain \(d\). Writing \(w=r(w)s(\sigma)\) using the given continuous
section, take \(t(w)=r(w)_N d(\sigma)\). The coboundary formula gives the
multiplication law. Normalization gives \(t(1)=1\), which yields the
required restriction even when the original section does not preserve the
identity.
