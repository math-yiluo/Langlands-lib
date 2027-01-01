# Estimates after projection to irreducible data

`StandardChart.Return.projected_estimates` concerns continued operators in both
directions for inducing data $A$ and $B$, with $B$ irreducible, admissible and
equipped with an invariant positive form. For each direction the families
for $A$ and $B$ have the same initial region. An intertwiner $T:A\to B$ induces
maps on both compact pictures. Composing those maps with the norm models for
$B$ gives two maps $M_0,M_1$ out of the compact pictures for $A$.

Let $J,O$ denote the forward and reverse operators on the pictures for $A$.
The proof gives, for every unitary parameter regular for both,

$$
\langle M_0 O g,M_0 f\rangle=k\langle M_1 g,M_1 J f\rangle,
\qquad \|M_0 f\|\le C\|M_1 J f\|
$$

with $k\ne 0$ and both constants independent of the parameter. This is the
compact comparison needed to handle inducing data with several constituents.

The argument starts on the dense set obtained by simultaneously imposing the
nonvanishing conditions of `compactAdjunction` and `irreducible_bound` for $B$
and of the two denominators for $A$. `ReturnScalar` gives the image of each
numerator under the induced map there. Cancelling the corresponding denominator
reduces the two claims to the estimates for $B$.

At any common regular unitary point for $A$, both evaluated and projected
operators are continuous by polynomiality of the numerators and nonvanishing
of the denominators. The auxiliary lemma `tests_at` takes limits within the
dense set, using uniqueness of limits for the scalar identity and closedness
of the order for the inequality. This extension precedes restriction to the
twisted parameter space.
