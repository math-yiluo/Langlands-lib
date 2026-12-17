# The Grassmannian of a product of coefficient algebras

Let \(G\) be a group scheme over \(\operatorname{Spec} k[[t]]\). For a
commutative \(k\)-algebra \(B\), `Grassmannian G B` is the set of isomorphism
classes of framed torsors of `Langlands.GroupScheme.Loop.Framed`: an fppf
torsor under \(G\) on the disc \(\operatorname{Spec} B[[t]]\) together with
a section over the punctured disc \(\operatorname{Spec} B((t))\). This module
proves that this set turns finite products of coefficient algebras into
products of sets.

**Main result** (`Langlands.GroupScheme.Loop.bijective_mapGrassmannian_of_bijective`).
Let \(I\) be a finite type and \(\pi_i : B \to C_i\) maps of \(k\)-algebras
such that \(B \to \prod_i C_i\) is bijective. Then
\[
\operatorname{Grassmannian}(G, B) \longrightarrow \prod_i
\operatorname{Grassmannian}(G, C_i),\qquad w \mapsto
(\texttt{mapGrassmannian}\ G\ \pi_i\ w)_i
\]
is bijective.

## The general statement

In the namespace `GrassmannianProduct`, the maps \(\pi_i\) are only assumed
to induce isomorphisms of schemes
\(\coprod_i \operatorname{Spec} C_i[[t]] \to \operatorname{Spec} B[[t]]\)
and \(\coprod_i \operatorname{Spec} C_i((t)) \to \operatorname{Spec}
B((t))\) (the hypotheses `IsIso (Sigma.desc ...)` and
`IsIso (puncturedDesc π)`). Under these hypotheses
`GrassmannianProduct.bijective_mapGrassmannian` states the bijection above.

*Surjectivity.* Given framed torsors \(z_i\) over the \(C_i\), their torsors
are changes of group of torsors under the restrictions of the disc group of
\(B\) (`factorTorsor`, through the group comparison `comparison`). These
are glued over the disc of \(B\) by `Descent.DisjointTorsors.assemble`
(`assembledTorsor`). The frames are glued on the coproduct of the punctured
discs and composed with the inverse of `puncturedDesc` (`frameLeft`,
`assembledFrame`); `ι_frameLeft` computes the glued frame on each punctured
disc. This gives the framed torsor `assembled π z`, and
`map_assembled_rel` shows that its image over \(C_i\) is isomorphic to
\(z_i\), through `factorHom` built from `Descent.DisjointTorsors.componentHom`.

*Injectivity.* `rel_of_map_rel` shows that two framed torsors \(x, y\) over
\(B\) whose images over every \(C_i\) are isomorphic are isomorphic. The
componentwise isomorphisms are transported to isomorphisms between the
restrictions of \(x\) and \(y\) to the components of the disc and glued by
`Descent.DisjointTorsors.assembleHom`. That the glued isomorphism carries
the frame of \(x\) to that of \(y\) is checked after composing with each
inclusion of a punctured disc of a factor; these inclusions are jointly
epimorphic since `puncturedDesc` is an isomorphism.

## Finite products

The section `FiniteProduct` verifies the hypotheses when
\(B \to \prod_i C_i\) is bijective and \(I\) is finite.
`isIso_sigmaDesc_specMap` states that `Spec` turns a finite product
decomposition of a ring into a coproduct decomposition, using Mathlib's
`sigmaSpec`. Power series and Laurent series with coefficients in a finite
product are computed coefficientwise (`discMap_pi_bijective`,
`puncturedMap_pi_bijective`; for Laurent series, the support of the
preimage lies in the finite union of the supports of the factors, which is
partially well ordered). Hence `isIso_discDesc` and `isIso_puncturedDesc`
hold, and the main result follows from the general statement.
