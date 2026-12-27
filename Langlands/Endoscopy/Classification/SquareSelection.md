# A square selecting one restricted character

`SquareSelectionStatement` supplies local auxiliary tests for the positivity criterion in `SquareComparison`. It is motivated by selection of auxiliary representations in Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.7)–(7.4.16), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.1)–(8.4.10). The square construction is a local deduction from density on the Hecke algebra of a compact open level and character separation.

Let $H$ be a `LocalGroup` with regular, right invariant Haar measure. The designated open subgroup has index one or two. Let $\pi_i$ be a finite family of irreducible admissible classes of the full group, possibly with repetitions. Fix $j$ and suppose only its full distribution character satisfies `HermitianTrace`,
$$
 \Theta_j(f^*)=\overline{\Theta_j(f)},\qquad f^*(x)=\overline{f(x^{-1})}.
$$
This hypothesis does not assert positivity of the character or unitarity of the representation.

For any positive real $c$ there is an `IsIdentitySquare` test $t$, a full Hecke square plus its twist by a smooth unitary character equal to $-1$ off the subgroup, such that
$$
 \Theta_i(t)=\begin{cases}
 c & \text{if }\Theta_i\text{ and }\Theta_j\text{ agree on all tests supported in the subgroup},\\
 0 & \text{otherwise}.
 \end{cases}
$$
The condition in the first line is `SameRestriction`. It accounts for all occurrences with identical restricted character, including coincidences caused by a component twist. To isolate one auxiliary label in a product comparison one still needs separation of distinct labels by the available restricted characters and the appropriate trace normalization.
