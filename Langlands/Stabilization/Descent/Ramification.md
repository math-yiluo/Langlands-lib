# Restricting the auxiliary parameter to inertia

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.6.5, pp. 846–847, use the restriction of a central cohomology class
to inertia to characterize the image of the covering map. This module
computes that restriction in the coordinates of `DescentCharacterFibre`
and `SharpInertia`.

Fix a place outside \(V\) and an auxiliary presentation \(d:Z\to B\).
Assume inertia acts trivially on \(\ker d\), as supplied by
`Sharp.unramified` when inertia fixes the covering centre. For \(b\in B\)
choose \(z\) above \(b\) and put
\[
 c(b)(w)=z^{-1}w(z).
\]
Two lifts differ by a fixed element. The same argument applied to the
quotient of the lift of a product by the product of the lifts proves
multiplicativity. Thus `Sharp.correction` is well defined. On the
ambient quotient of pairs `Sharp.normalize` sends \([a,b]\) to
\(a/c(b)\). It kills boundaries, its kernel consists of boundaries,
and every function occurs by taking second entry \(1\).

`Edges.ramification` composes this normalization with restriction and
projection to the auxiliary complex. On a lifted cycle \((t,s)\) the
result at inertia element \(w\) is
\[
 \frac{h(q(t(f(w))))}{z^{-1} w(z)},\qquad d(z)=p(s),
\]
where \(f\) is the inertia map into the global Weil group.
Equivariance of \(d\) and the second cycle equation give a value in
\(\ker d\). The first cycle equation gives the crossed homomorphism
identity, which becomes multiplicativity by triviality of the action
on this kernel. The formula therefore gives a homomorphism from
parameters to homomorphisms from inertia into the centre.

`Edges.ramification_iff` combines injectivity of normalization with
`Edges.inertia_iff` to identify its kernel with the inverse image of
the covering range. This calculation uses the abstract inertia group.
Identification with a character on integral points requires a further
local duality comparison.
