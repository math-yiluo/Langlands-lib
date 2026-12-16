# Geometric pro-étale stalks as sections of inverse images

Let \(X\) be a scheme and \(t:\operatorname{Spec}K\to X\) a point
with \(K\) algebraically closed. A lift \(x\) of \(t\) to a weakly
étale \(U\to X\) gives the section
\[
  (x,\mathrm{id}):\operatorname{Spec} K\longrightarrow
       U\times_X\operatorname{Spec}K
\]
called `geometricProEtaleSection`. The section itself makes sense
over an arbitrary field.

For sheaves with values in a Grothendieck abelian category \(A\),
`ProEtaleGeometricEvaluationStatement` identifies two functors by
a natural isomorphism
\[
  P_{\bar t}\simeq (t^*P)(\operatorname{Spec}K).
\]
The left side is the stalk at `geometricProEtalePoint t`, computed
as a colimit over pointed weakly étale neighbourhoods. The right
side evaluates `ProEtale.upperStar` at the terminal object of the
small pro-étale site of the field. For schemes in universe \(u\),
the morphisms of \(A\) and its Grothendieck abelian structure have
universe \(u+1\).

The comparison must take the germ map at \((U,x)\) to the composite
of the adjunction unit on \(U\) and restriction along \((x,\mathrm{id})\).
This specifies the comparison on the entire colimit diagram.

This formulation arises from the specialization in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Lemma 7.7.5 (p. 130).
It connects specialization on site points to geometric evaluation
on the underlying sheaves of abelian groups. Linearity for condensed
coefficients and identification with geometric Tate modules are
separate questions.
