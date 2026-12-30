# The principal action on pairs

Evaluate the family over the algebraically closed ground field of a
smooth separated integral curve with Noetherian underlying space.
Choose disc coordinates at every point and finitely many marks. Use a
smooth affine group scheme acting on \(V\), an invariant affine map
\(\chi\), a parameter and a reference Higgs object with disc sections
at the marks. Fix an open \(O\) of \(V\) and a stabilizer evaluation
for a commutative group scheme \(J\) on the characteristic base that
is affine, flat and locally of finite presentation.

Write \(\pi\) for the principal homomorphism of rational centralizer
points to local Picard classes. Its away part is a homomorphism
`principalAway` since setting the marked entries equal to the identity
preserves multiplication. The marked components act on the tuple of
local Springer points by `principalMarkedAction`. At each mark the two
action laws follow from those of `DiscLoop.sectionAction`, since
\(\pi\) takes the identity to the identity and preserves products.

`principalPairAction` combines these operations on the product of
Springer tuples and away classes. It sends \((y,A)\) to
\[
  (\operatorname{loopSmul}(\pi(g)|_s,y),\ \pi(g)_{\rm away}A).
\]
The action laws on the second factor reduce to the homomorphism laws
and associativity.

For `principalPairIso`, require closed marks and the hypotheses of
`orbitPresentation`. The evaluation presents a gerbe on \(O\), the
parameter off the marks lands in an open whose inverse image lies in
\(O\), and every centralizer torsor on each marked punctured disc admits
a section. Form Higgs objects from the pairs using `realizeAway` for
the global torsor coordinate. The given point \(g\) yields a change of
global coordinate over its marked tuple by `orbitPrincipalEquiv`.
Together with the local move this gives an arrow by the presentation,
hence an isomorphism of the two Higgs objects. The construction uses
chosen bijections for the individual changes.
