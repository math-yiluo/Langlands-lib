# Height projection in real twisted charts

In *Stabilisation de la formule des traces tordue*, vol. 1 (2016),
Mœglin–Waldspurger V.1.2, p. 473, the cutoff on the ambient height
space is chosen equal to one on the projection of the support of the
Levi cutoff. V.1.3, p. 474, uses cutoffs equal to one in a neighborhood
of the height image of the support. `RealHeightProjectionStatement`
provides the height geometry for these operations.

In coordinates given by a family of invariant rational characters,
`realHeight` has \(i\)-th coordinate
\(H_{G,i}(g)=a_i+\log|\chi_i(g)|\). The absolute value is the ordinary
real one and the logarithm is natural. The first assertion is that
this explicit height is smooth for the finite-dimensional real Lie
group structure on the real points, with their evaluation topology.

For the second assertion, write \(v\) for the base point height of the
Levi chart. Use a group morphism \(j:M\to G\) and chart map
\(x\mapsto j(x)y\), allowing a base point with ambient coordinates \(y\).
Suppose the restrictions of the chosen characters are
\(j^*\chi_i=\sum_k R_{ik}\psi_k\) in additive character notation. Then
`projectRealHeight` is the continuous affine map
\[
 P(Y)_i=H_{G,i}(y)+\sum_k R_{ik}(Y_k-v_k),
 \qquad H_G(j(x)y)=P(H_M(x)).
\]
For a twisted Levi embedding and bases of invariant characters this
is the projection between the affine height spaces. The formula only
uses the displayed restriction identities, so the assertion applies
also to redundant families and any morphism satisfying those identities.

For each compact set of Levi heights there exists a smooth compactly
supported ambient cutoff equal to one near each point of its projection.
In particular, for every smooth compactly supported Levi cutoff \(b\)
there exists such a cutoff \(c\) for the topological support of \(b\),
with
\[
 c(H_G(j(x)y))\,b(H_M(x))=b(H_M(x)).
\]
This result supplies the cutoff on height space. The use of that cutoff
in the weighted character formula requires the character identities.
