# Integral orders of root products on unramified quotients

Let $F$ be a nonarchimedean local field with normalized additive valuation
$\nu$ extended to its separable closure. Suppose $Z$ represents an integral
regular parameter for the Weyl orbit defined by $S$, with an unramified
Galois action on the root datum. Let $R$ contain $S$ and be closed under
reflections in its own roots. Write $P_R$ for the product of $Z(\alpha)$
over the roots of $R$, including both signs.

`RegularParameter.integralRootOrders` proves `ToralPoint.IntegralRootOrders`
for $Z,R$. There are natural numbers $a,c$ such that
$$
\nu(P_R)=a,\qquad \nu(P_{R^c})=2c.
$$
The assertion concerns orders normalized over $F$, even though individual
root values can have fractional order.

For an element of inertia the action on the root datum is trivial. The
rationality of the orbit therefore gives an element of the Weyl group
for $S$ which describes the action on the character evaluations. By
`InducedDiagramProof.leviWeyl_sub` this transformation is realized by
an element of the Weyl group for $R$. It permutes the factors of $P_R$.
By `Langlands.Ngo.complementaryRoots` it also preserves the product $r$
formed by choosing one root from each opposite pair outside $R$. Both
products thus belong to the fixed field of inertia.

Regularity makes all products nonzero. Integrality gives nonnegative
valuation on each factor. The integer valuation theorem for the inertia
fixed field in `TameStage` then gives natural orders $a,c$ for $P_R,r$.
Cancelling $P_R$ in the full product formula from `complementaryRoots`
identifies $P_{R^c}$ with $r^2$ up to a sign, giving the stated even order.
