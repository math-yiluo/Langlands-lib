# Lifting ordinary partial sums to Witt sums

The theorem `wittSums` proves `WittSumsStatement` over an arbitrary commutative ring. Let $S_n(x)$ be the sum of the first $n$ evaluations of the Witt vector $x$, assumed to have zero limit. Its first coordinate is represented by the ordinary partial sum family $t$ of $x_0$.

Write $[a]$ for the Teichmüller lift. The vector
$$
b=[t]+x-[t+x_0]
$$
has first coordinate zero, so deleting this coordinate gives $z$ with $Vz=b$. The limit of $b$ vanishes because $x$ and $x_0$ have zero limit. Naturality and injectivity of $V$ imply that $z$ has zero limit as well.

The relation $e_{n+1}(t)=e_n(t+x_0)$ makes the Teichmüller terms telescope. Induction on $n$ in `peel` gives
$$
 S_n(x)=[e_n(t)]+V S_n(z).
$$
The two summands have disjoint Witt coordinates, so their addition is coordinatewise by `WittVector.coeff_add_of_disjoint`. In `sumsCoord`, induction on the coordinate now gives a representing family for each coordinate, passing from $x$ to $z$ in the successor step. Assembling the chosen families gives a Witt vector with the required evaluations.
