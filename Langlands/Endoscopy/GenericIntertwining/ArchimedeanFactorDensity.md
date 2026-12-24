# Ordered products in contracting coordinates

In a `ContractingChart` with coordinate map \(c:E\to N\), `law` is
the group product expressed on the vector space,
\[
m(x,y)=c^{-1}(c(x)c(y)).
\]
The derivative of \(m\) at the origin is addition. Indeed, each
restriction of \(m\) to a coordinate axis is the identity since
\(c(0)=1\). The chain rule on these axes gives both restrictions of
the derivative, which determine it by linearity.

Suppose \(E\) is finite dimensional and \(L,R\) are continuous linear
maps with \(L+R=1\), both commuting with the contracting family.
If \(x\mapsto m(Lx,Rx)\) is bijective, `measurePreserving_law`
proves that it preserves every additive Haar measure on \(E\).
Its derivative at zero is the identity by the formula above, and
the map commutes with the contractions by equivariance of \(m\).
Apply `measurePreserving_of_contraction` with a constant parameter.

This calculation separates the nonlinear change of variables in an
ordered factorization from the linear identification of the summands.
It uses only the chart hypotheses, without a choice of basis.
