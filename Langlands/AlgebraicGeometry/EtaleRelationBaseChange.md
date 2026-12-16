# Inverse image of a quotient by varying relations

This is a sheaf-theoretic step in the description along strata in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §5.5, printed pp. 98–99.
It applies to any morphism \(f:Y\to X\), including the immersion of a
locally closed stratum.

Let \(M\) be an abelian group. The map `sections q U` takes a single
element of \(M\) to the section over \(U\) that it determines through
a map \(q:\underline M_X\to F\). Given also \(r:\underline M_Y\to T\),
`IsInverseImage f q r` requires a morphism \(\eta:F\to f_*T\) with
two properties.

* On any étale \(U\) over \(X\), \(\eta\) carries the section defined by
  \(m\) through \(q\) to the section defined by \(m\) through \(r\) on
  \(U\times_X Y\).
* For any abelian étale sheaf \(H\) on \(Y\), every morphism
  \(F\to f_*H\) factors uniquely as \(\eta\) followed by \(f_*b\)
  for \(b:T\to H\).

Here `directImage` evaluates on the actual base changes of étale
objects. The second condition is the universal property of \(f^{-1}F\).
The first identifies the map from the constant sheaf under this
description.

`EtaleRelationBaseChangeStatement` concerns a family of subgroups
\(N_x\subseteq M\) for which each condition \(m\in N_x\) defines an
open subset of \(X\). It asserts that the quotient sheaf of
`EtaleRelationQuotient` for \(N_{f(y)}\), with its projection, has
these properties for the quotient and projection on \(X\). If
\(N_{f(y)}=A\) throughout \(Y\), the constant sheaf of \(M/A\)
with `constantProjection Y A` has the same properties. In particular,
this gives constancy with specified representatives on any stratum
where the relations are fixed.
