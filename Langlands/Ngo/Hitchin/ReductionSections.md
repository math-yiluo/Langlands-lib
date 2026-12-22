# Evaluating a reduction at a section

For the comparison of the two Picard kernels in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§4.8.2 and 4.9.1–4.9.3, a
reduction over a parameter \(T\) consists of a \(J\)-torsor on \(X_T\)
with an equivariant map to the pullback of \(K\). Here \(J\) acts
through the change of group \(j:J\to K\). Given a section of the torsor,
`evaluation` composes it with this map and projects to \(K\).

`point_eq_of_evaluation` trivializes two torsors using chosen sections.
If their evaluations agree, equivariance identifies the maps on the
whole trivial torsor. The resulting isomorphism of reductions gives
equality of points in the representing group. `restrict_evaluation`
pulls back a chosen section and uses the projection of the restricted
torsor to show that evaluation commutes with restriction.

Conversely, `exists_evaluation` starts with a section \(y\) of the
target on \(X_T\) and equips the trivial \(J\)-torsor with the map
\(g\mapsto j(g)y\). The unit section evaluates to \(y\) and the
unframed class is trivial. These arguments require a choice of section
for evaluation and make no assertion that this choice is unique.
