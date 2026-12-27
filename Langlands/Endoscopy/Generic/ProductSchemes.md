# Stable Lie classes for a product of group schemes

`ProductSchemesStatement` derives the product coordinates used for
ordinary transfer to a pair of factors in AGIKMS, *Local Intertwining
Relations and Co-tempered A-packets of Classical Groups*, Appendix D.3.
It is a geometric input to the comparison of stable orbital distributions.

Let \(H,L,R\) be affine group schemes locally of finite type over a
nonarchimedean local field \(F\). Suppose two group homomorphisms
\(p:H\to L\) and \(q:H\to R\) give bijections
\[
  H(X)\longrightarrow L(X)\times R(X)
\]
for every scheme \(X\) over \(F\). There are a topological group
isomorphism \(d:H(F)\to L(F)\times R(F)\) given by these projections and
a continuous linear equivalence \(e\) of the corresponding Lie algebras
given by their differentials. The Lie bracket splits under \(e\) and the
rational adjoint action is equivariant for \(d\) and \(e\).

Use the same \(e,d\) for any extension \(K/F\) and any three Lie kernels
with a common additive character. Suppose \(d\) carries the ambient Haar
measure of \(H\) to the product of the ambient Haar measures of \(L,R\).
Each kernel must give the largest compact open subgroup of each regular
stabilizer volume one, using its normalized Haar measure. Let \(y\) be a
rational Lie element such that every rational point of its \(H(K)\)-orbit
and both projected points are regular. Then `ClassProduct` holds at \(y\).
This includes the orbit tests over \(F\) and \(K\) and compatibility of
the quotient measures with the product coordinates.
