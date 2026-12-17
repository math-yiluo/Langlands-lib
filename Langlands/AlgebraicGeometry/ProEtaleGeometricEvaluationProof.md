# Proof of the stalk comparison for geometric evaluation

Let \(t:S=\operatorname{Spec}K\to X\) be a geometric point with \(K\)
algebraically closed. For a pro-étale sheaf \(P\) on \(X\) valued in a
Grothendieck abelian category, `proEtaleGeometricEvaluation` proves
`ProEtaleGeometricEvaluationStatement` by constructing a natural isomorphism
\[
  e_P:P_{\bar t}\xrightarrow{\sim}(t^*P)(S).
\]
Write \(\Phi\) for the site point `geometricProEtalePoint` defined by
the identity of \(S\), and \(F\) for base change along \(t\).

## Transport of lifts

For an object \(U\) over \(X\), the lifts of \(t\) to \(U\) are in
bijection with the sections of \(F(U)\to S\). The forward map takes
\(x\) to \((x,\mathrm{id})\), and the inverse composes the section
with the projection to \(U\). The pullback identities give both inverse
laws and naturality. Hence `pointIso` identifies the site point at
\(t\) with the point \(\Psi\) induced by \(\Phi\) along \(F\).
By `toPresheafFiber_sheafFiberIso_inv_app` applied to the inverse
point isomorphism, the induced map of stalks carries the germ at
\(x\) to the germ at the section \(s_x=(x,\mathrm{id})\).

## The unit on each factor

The stalk at \(\Psi\) and the composite of \(t^*\) with the stalk at
\(\Phi\) have the same right adjoint. Indeed, on \(U\) the skyscraper
for \(\Psi\) is a product indexed by \(\Phi(F(U))\), exactly the
evaluation at \(U\) of the direct image of the skyscraper for \(\Phi\).
Uniqueness of left adjoints gives `baseChangeIso`, a natural isomorphism
\(b_P:P_\Psi\to(t^*P)_\Phi\). The component of the skyscraper unit
at a given factor is the corresponding germ map. Thus projecting
`Adjunction.unit_leftAdjointUniq_hom_app` onto the factor indexed by
\(s_x\) gives `baseChangeIso_germ`,
\[
 b_P\circ\operatorname{germ}^{\Psi}_{U,s_x}
 = \operatorname{germ}^{\Phi}_{F(U),s_x}\circ\eta_{P,U},
\]
where \(\eta_{P,U}:P(U)\to (t^*P)(F(U))\) is the component of
the unit of \(t^*\dashv t_*\).

## Evaluation over the field

Finally the identity neighbourhood with the identity lift has a
unique map to every pointed neighbourhood of \(\Phi\). Restriction
along these maps induces `fieldIso` from the stalk to evaluation
at \(S\). The inverse is the germ at the identity lift. Restricting
along the identity leaves a section unchanged. Conversely, taking a
germ after restricting along a marked section recovers the original
germ by the colimit relation and `map_identityLift`. Naturality follows
from naturality of the germ at the identity.

Applying this last comparison to \(t^*P\) and composing the three
isomorphisms gives
\[
 e_P\circ\operatorname{germ}_{U,x} = (t^*P)(s_x)\circ\eta_{P,U}.
\]
Here the restriction uses precisely `geometricProEtaleSection t U x`,
since the first comparison sent \(x\) to that section.
