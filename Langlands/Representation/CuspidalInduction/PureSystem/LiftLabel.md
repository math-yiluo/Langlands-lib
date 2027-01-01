# Lifting across a relatively open inclusion

Let $H\le J$ with $J$ compact of invertible pro-order and $H$ open
inside $J$. Given a simple smooth $H$-module $Y$, `lift_label` constructs
a simple smooth $J$-module whose restriction contains $Y$. These are the
hypotheses available for the Levi groups of a [lowered plane](Planes.md).

Identify $H$ with its subgroup inside $J$ and apply compact induction
there. The [unit map](../../Induction/OpenAdjunction.lean) sends a nonzero
vector of $Y$ to a nonzero function, as evaluation at the identity shows.
By smooth Maschke and [`atom_projection`](../Subfactors.lean#L41), project
the induced representation into a simple subrepresentation with nonzero
image of that function. Restrict the projection and compose with the unit
map to witness `Appears`.
