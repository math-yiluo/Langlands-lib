# Torsors over a disjoint decomposition of the base

Let \(p_i : Z_i \to S\) be a family of morphisms of schemes whose induced map
\(\coprod_i Z_i \to S\) is an isomorphism, and let \(G\) be a group scheme
over \(S\). The module `Langlands.GroupScheme.Descent.DisjointTorsors`
shows that fppf torsors under \(G\) can be glued from fppf torsors under the
base changes \(p_i^*G\), and that equivariant isomorphisms can be glued in
the same way. This is the standard fact that a sheaf on a disjoint union is
the family of its restrictions to the pieces, applied to torsors.

## Transport of actions

The first sections are general. For a monoidal functor \(F\), `map_smul`
computes the image of an action on generalized points. Given an action of a
monoid object \(N\) on \(Y\) and isomorphisms \(F(M)\cong N\),
\(F(X)\cong Y\), `transportedSmul` transports the action to one of \(F(M)\)
on \(F(X)\); `map_one_smul` and `map_mul_smul` prove its unit and
associativity laws from those of the given action. In a cartesian monoidal
category, `isIso_leftSMul_of_iso` shows that invertibility of the shear map
\((m,x)\mapsto(m\cdot x,x)\) is preserved by such a transport.

## Gluing torsors

For torsors \(P_i\) under \(p_i^*G\), `underlying p P` is the disjoint union
of the \(P_i\), as a scheme over \(S\). By `component_isPullback`, its
restriction to \(Z_i\) is \(P_i\); `componentIso` names this isomorphism.
The proof of `component_isPullback` pastes the pullback square of a
coproduct inclusion along a coproduct of morphisms
(`isPullback_sigmaι_sigmaMap`, in the module
`Langlands.AnthropicFLT.P2M.Sol.S_AlgebraicGeometry_IsZariskiLocalAtTarget_sigmaMap`)
with the square given by the isomorphism \(\coprod_i Z_i \cong S\).
The actions of the \(P_i\) transported along these isomorphisms
(`smulComponent`) define, through the fully faithful functor
`Langlands.GroupScheme.Descent.DisjointComponents.restrictionFullyFaithful`
(restriction of schemes over \(S\) to the family of their restrictions to
the \(Z_i\), in the module `Langlands.GroupScheme.Descent.DisjointComponentHoms`),
a single action `smul` of \(G\) on the disjoint union
(`DisjointComponents.overHom`). The unit and associativity laws are checked
on each component (`map_unit`, `map_mul`), and so is invertibility of the
shear map (`isIso_map_leftSMul`).

`assemble p P` is the resulting fppf torsor under \(G\). Flatness, local
finite presentation and surjectivity of its structure map follow from those
of the \(P_i\), since these properties are local on the target (the
theorem `solution` of the module named above, for a coproduct of morphisms)
and the structure map is the disjoint union of the structure maps of the
\(P_i\) followed by the isomorphism \(\coprod_i Z_i\cong S\). `componentHom p P i`
is the equivariant isomorphism between the restriction of `assemble p P` to
\(Z_i\) and \(P_i\).

## Gluing isomorphisms

For two torsors \(Q, R\) under \(G\), `assembleHom p b` glues a family of
equivariant isomorphisms \(b_i\) between the restrictions of \(Q\) and \(R\)
to the \(Z_i\) into an equivariant isomorphism \(Q\cong R\). Its underlying
isomorphism is the preimage of the family under the fully faithful
restriction functor; equivariance is checked on each component by
`isModHom_of_components`. `map_assembleHom` states that its restriction to
\(Z_i\) is \(b_i\).

No finiteness of the index type is assumed in this module.
