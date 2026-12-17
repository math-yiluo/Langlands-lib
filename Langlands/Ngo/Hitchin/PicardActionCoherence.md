# Coherence of twisting on the characteristic fibre

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.3.2, p. 58,
describes the Picard groupoid action by twisting. This module proves the
unit and associativity laws for the bifunctor `picardAction A a h` over a
fixed section $a$. It uses the same affine groups and stabilizer evaluation
as `PicardAction`. Write $R*P$ for twisting the Higgs pair $P$ by the
$J_a$-torsor $R$. The comparison maps work with any specified contracted
products and any torsor $I$ equipped with a section $s$ as unit.

## Action on the twist

On a test scheme a representative of a point of the twisted bundle is a
pair $(p,r)$ with $p$ in $R$ and $r$ in the bundle of $P$. Denote its
image `rep` by $[p,r]$. The descended field there is the field at $r$.
Consequently `evaluate_rep` identifies their stabilizer evaluations, and
$G$-equivariance of the quotient gives
$T_j[p,r]=[p,T_jr]$. By locally lifting a point of the quotient this proves
`HiggsFiber.action_twist`, equality of the action constructed from the
twisted field with the residual action of `TwistedTorsor`.

This equality permits the same iterated quotient to be used with the
residual action. The unit and associator for torsor twists then preserve
the descended fields by `unitHom_descend` and `associator_descend`.
The resulting maps are isomorphisms in the fibre groupoid.

## Comparison maps and identities

* `twistUnitIso` sends $r$ to $[s,r]$ in $I*P$.
* `twistAssocIso` sends $[[p,l],r]$ in $(R\otimes L)*P$ to
  $[p,[l,r]]$ in $R*(L*P)$.

`rep_twistMap` shows that changing either factor acts on the corresponding
representative. The two naturality identities follow by computing with
these formulas. Such computations suffice by `twist_ext` and
`twist_product_ext`, which test equality after lifting first through the
twisting quotient and then through the contracted product.

The two sides of `twist_triangle` send $[p,r]$ to $[p,[s,r]]$.
For `twist_pentagon` a further local lift of a product point reduces both
composites to sending $[[[p,l],m],r]$ to $[p,[l,[m,r]]]$. These identities
concern the groupoids for one parameter. Change of the parameter scheme
is a separate question.
