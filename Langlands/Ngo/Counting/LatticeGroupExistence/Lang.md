# Lang's map for a positive power of geometric Frobenius

`langPower` proves surjectivity of $h\mapsto h/\sigma^n(h)$ on geometric
points of a geometrically connected commutative group scheme of finite type
over a finite field $k$, for every $n>0$. The operator $\sigma$ uses the
geometric convention of `GaloisPoint.commutativeLang`.

Choose the subfield $E$ of degree $n$ in $\Omega=\bar k$ by
`Langlands.exists_finiteIntermediateField_finrank`. The base change $H=G_E$
is of finite type and connected by geometric connectedness. Apply
`commutativeLang` over $E$.

To transport this solution, `IsAlgClosure.equiv` gives an $E$-isomorphism
$e:\bar E\to\Omega$. Change the coefficients of $H$-points by $e$ and apply
the inverse of `affinePointsBaseChangeMulEquiv`. This gives a multiplicative
map $r:H(\bar E)\to G(\Omega)$ with an explicit right inverse from $e^{-1}$
and the forward base change equivalence. The underlying scheme map uses the
first pullback projection. The identity

$$ \sigma_k^n(e(z))=e(\sigma_E(z)) $$

follows from $|E|=|k|^n$ and the characterization of geometric Frobenius as
the inverse of the cardinality power. Consequently $r$ intertwines the two
point operators. Applying $r$ to the Lang equation for the chosen preimage
gives the claimed equation over $k$.
