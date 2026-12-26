# Derived caps on a summand

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4.7–7.4.9
and Proposition 7.7.4, uses the degree-lowering action on cohomology and
its diagonal blocks in the support argument. This module treats an earlier
step in applying that argument to a stable summand. It gives a sufficient
condition on a projector in the derived category for restriction of the
cap operators on total ordinary stalks.

For an action map $c:H\otimes A\to A$ and a retract $C$ of $A$ with maps
$i:C\to A$ and $r:A\to C$, `derivedCap.restrict` is the composite
$r\circ c\circ(1\otimes i)$. Suppose that $ir$ commutes with $c$.
The retract identity then makes both $i$ and $r$ intertwine the two action
maps. Applying `derivedCap.naturality` with the identity on $H$ proves
`restrict_i` and `restrict_r` for every class in the degree $-1$ stalk of
$H$. Since the stalk inclusion is injective, `restrict_smul` identifies
any generator on the summand with the restricted cap operator if the
inclusion preserves the action and that class realizes the generator on
$A$.

For `derivedCap.commutes` it suffices to realize each exterior generator
by some class on the ambient stalk. Naturality then gives commutation
with the generator for any endomorphism intertwining $c$. In `free`,
assume `IsCapProduct` and the product descent theorem in the form
`StalkProductActionStatement`. Injectivity of the product inclusion and
induction in the exterior algebra identify the action obtained by descent
with the prescribed action. The projector now satisfies the generator
test, so the second descent in the product theorem supplies a free action
on the summand compatible with both retract maps. The product comparison,
the generator lifts and commutation in the derived category are inputs.
