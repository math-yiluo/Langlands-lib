# Opposite induction and the chosen full Levi dual

These are full-group applications of the connected comparison of
AGIKMS v3, Theorem B.2.3(5), and the terminal extension in Appendix
B.4–B.5. Fix an `OppositeChart` with standard parabolic $R$, opposite
parabolic $Q$, and common Levi $M$. The ambient terminal family matches
the rational chart. There are two directions of comparison here.

## From standard to opposite induction

`insideDual` treats $M$ contained in the identity component. The input
is the connected Aubert duality relation for $A,Y$. The comparison uses
the two support spaces of full induction. `exchangedDual` treats $M$
containing the distinguished involution $\epsilon$ when both full
coefficients are irreducible with reducible restriction. In this case
the input is the connected duality relation between one nonzero proper
subrepresentation on each side. The complement is transported by
$\epsilon$. Both constructions give a rank $t$ and a `FullComparison`
with source $i_R A$ and target $i_Q Y$. They use `insideComparison` and
`restrictionComparison`, respectively, with `rationalAubertOppositeInduction`
providing the connected result.

## From opposite to standard induction

Let $\epsilon\in M$. Write $C,W$ for the full terminal functors and
$d_G,d_M$ for the numbers of simple roots. `assignedMate` uses the
matching terminal families, face and standard Levi compatibility, and
component conjugation in `fullMate`. For a full irreducible $A$,
`Matches.irreducibleRank` determines the single rank $t$ of its
restriction, including for a reducible restriction. An assignment
of the actual Levi extension $Y$ is given by an equivalence

$$
e: W_{d_M-t} A \simeq \delta\otimes Y
$$

with $\delta$ trivial on the connected Levi. The result includes

$$
C_{d_G-t}(i_Q A) \simeq
(\chi_z\widetilde\delta)\otimes i_R Y .
$$

Here $z$ is the exterior orientation sign of the face action and
$\widetilde\delta$ extends $\delta$ trivially across the identity
component of the ambient group. The proof supplies `rationalAubertExact`
to `fullMate`, then applies `FullComparison.assignLevi`.
`assignLevi_apply` identifies the change on vectors as `indAssigned`
applied to the original image. Thus on connected arguments of an induced
function the change is exactly $e$ on its values.

The result retains the product character for use in `untwistedModel`
and `untwistedImages`. Compatibility of a specified summand with that
character is a separate assignment condition.
