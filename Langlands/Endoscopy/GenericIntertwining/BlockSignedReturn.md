# Signed return on sections and reflected parameters

Fix irreducible tempered general linear blocks over a $p$-adic field.
We compare two operators from the pulled back parabolic to the original
one using the fixed Weyl lifts of AGIKMS v3 §1.7, pp. 24–25 and the
normalizing factors in §§2.1–2.4. This is a derived operator calculation.

Let $s^*=-\bar s$ and let $Z$ be `returnSign` from the scalar actions of
$-1$ on the inducing blocks. `chamberReturn` uses the inverse permutation's
gamma-scaled map at $w s$, with the standard identifications of
`BlockReturnInverse`. Write $U(s)$ for the same expression before gamma
scaling. The measured reverse map `opposite` includes the product of the
two signed lifts. `signed_section` uses `opposite_eval` to track both tensor
permutations, then `inducedEval_weylProduct_mul` to show the result is
$Z U(s)$ on every input. The calculation is pointwise in the group variable.

`gamma_reflected` gives $C_{w^{-1}}(w s^*)=Z\overline{C_w(s)}$.
Consequently the adjoint candidate `balancedOpposite` at $s$ equals
`chamberReturn` at $s^*$ as an intertwining map. The return sign is thereby
accounted for before applying any Whittaker functional. This equality uses
the actual rational presentation values, with the totalized inverse convention.

`reflected_dense` compares the result with `regularReturn` on a dense open
set in the return parameter by pulling the two regular loci back through
the permutation. `reflected_on_line` proves equality on a deleted neighborhood
of zero for every positive direction $d$. The reflected direction $w(-\bar d)$
is positive for the inverse permutation, and conjugating the line variable
preserves its punctured neighborhood filter.
