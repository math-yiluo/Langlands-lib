# Projecting a transferred cocycle

This is the coordinate calculation for `AdelicTorusLift`. Let $E/F$ be
a splitting field inside the chosen algebraic closure, let $p$ be a
projection of the adèles to a field $L$, and fix an embedding
$j:\overline F\to\overline L$ over $F$.

On $E\otimes_F\mathbb A_F$ the composite `projectTensor` sends
$a\otimes b$ to $j(a)p(b)$. Thus `projectUnit_val` identifies the
projection on idèles with any coordinate map on $\mathbb A_E$ having
these restrictions to $E$ and $\mathbb A_F$. The proof uses the
tensor description of the adèles and induction on tensors.

`projected` restricts the cochain along the decomposition homomorphism
and applies the projection to local points. The function `rowProduct`
multiplies evaluations along a row of a two-cochain. In `normProduct`
the cocharacters come from the Galois orbit of the given cocharacter.

Naturality of cocharacter evaluation for the resulting $E$-algebra
map gives `localPoint_evaluate`. Applying the two projection formulas
of `AdelicTorusTransfer` now gives `adelicLift_away` and
`adelicLift_base`. If the projections of all translates of the
two-cocycle are trivial the local class is trivial. If the same
condition holds outside the subgroup and the local decomposition map
factors through it, the remaining product is the norm-zero cochain
evaluated using the projected idèles.
