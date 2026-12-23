# Avoidance at all translates of a branch

Let $f$ be a nonzero polynomial over the ground field $k$ on the toral generator coordinates. Suppose the deck action on generators is linear and $n\deg(f)<|k|$, using total degree. For any one order $j$ of a jet, `exists_avoiding_jets` constructs compatible data on a whole marked fibre for which $f$ is nonzero on the order-$j$ vector at every branch. The polynomial itself need not be invariant.

The proof converts the condition at all translates into one nonvanishing test. Form `orbitProduct`, the product of the translates of $f$ under the deck action on the polynomial algebra. Each factor is nonzero by invertibility of the action, and its degree is at most $\deg(f)$ by linear substitution. There are $n$ factors. Passing to the splitting field preserves nonvanishing and does not increase total degree.

At one branch use `DiagonalAvoidance` to find a stabilizer-fixed vector $v$ on which this product is nonzero. By `aeval_carry`, evaluating $f$ on the translate by $(\sigma,\xi)$ gives $\sigma$ applied to the evaluation of the $\xi$-translate of $f$ on $v$. Every one of these evaluations is nonzero. This proves `FibrePoint.exists_orbit_ne_zero`.

Induct on the finite set of branches at which to require nonvanishing. To add a branch, replace its entire orbit by the data obtained from the vector just constructed, using it at every order. This gives nonvanishing throughout that orbit and keeps the previous data off it. The final step takes the whole fibre. In particular the size bound depends on the deck group and the polynomial degree and is independent of the number of branches.
