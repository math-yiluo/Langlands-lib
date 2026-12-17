# Pullback to the maximal torus

The map on coordinate rings in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §1.1, Theorem 1.1.1, is determined by a single test. The identity
on the toral algebra corresponds to a torus tangent $v$ by `toralTangent`.
Evaluating the functions on the ambient Lie algebra at $di(v)$ gives the
unique pullback. Naturality and injectivity of the toral coordinates identify
its composite with any point $x$ with evaluation at the image of the tangent
corresponding to $x$.

`weyl_action` realizes the action on coordinates over every test ring. The
normalizer image theorem `Langlands.GroupScheme.weylGroup` supplies a
representative $n$ whose action on characters sends $\chi$ to
$\chi\circ\sigma^{-1}$, with $\sigma$ conjugation by $n$. Apply
$\sigma^{-1}$ to the torus dual-number point. The second coefficient of
each character is the value of the corresponding Weyl translate, and the
image under $di$ is the conjugate by $n^{-1}$. At the universal point this
proves `restriction_mem`, since adjoint invariants have equal values on
those two vectors. This argument does not use the characteristic bound.
