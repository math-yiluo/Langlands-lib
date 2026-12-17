# Open reductions with prescribed components

This module constructs reductions for the component description in the
proof of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma
4.10.2, pp. 71–72. It uses the groups and labels of `NeutralKernelLabels`.

Fix a neutral inclusion \(J\to K\), a support \(D\) and a test scheme
\(T\) over \(k\). Write \(Y=T\times_k X\) and \(M=\prod_{v\in D} C_v\)
for the product of the component groups. For a locally constant map
\(d:|T|\to M\), `Support.locus` selects the points of \(K_Y\) over
which, whenever the image in \(X\) is \(v\in D\), the label equals the
\(v\)-coordinate of \(d\) at the parameter. Each mismatch is the
intersection of a closed component condition with the pullback of a
closed condition on the parameter. There are finitely many pairs of
points and component values to consider, so the selected locus is open.
`cover` uses `hit` and existence of a point in a pullback over a pair
of compatible points to prove surjectivity onto \(Y\).

`val_mul` computes the components of a product on any \(Y\)-scheme
\(W\). Translation by \(J_Y\) preserves them (`val_smul`). If two
sections \(a,b\) over \(W\) agree in all relevant components, \(b/a\)
has trivial components. By `label_iff` its projection to \(K\) lands
in the image of \(J\). The universal property of the open immersion
gives a morphism into \(J\), hence a section of \(J_Y\) over \(W\).
Cancellation and monicity give uniqueness (`orbit`). The open immersion
argument works also when \(W\) has nilpotents.

`openReduction` lifts the action to a stable open subscheme and checks
the action laws after composing with its inclusion. Simple transitivity
on all tests makes the torsor comparison an isomorphism. The open
subscheme inherits flatness and local finite presentation from the
ambient space, and the covering condition gives surjectivity.
`Support.model` applies this construction to the locus above, using
smoothness of \(K\). Its torsor comes with the inclusion into \(K_Y\)
as equivariant map.

`toOpen` factors another reduction through an open reduction when the
ranges are nested. The resulting equivariant map of torsors is an
isomorphism. `thin_of_open` proves uniqueness of arrows to any reduction
isomorphic to such an open one, by cancellation against the inclusion.
