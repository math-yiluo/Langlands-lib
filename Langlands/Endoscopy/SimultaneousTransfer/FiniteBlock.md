# Finite inversion with component indices

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.4.9 (4)–(5), pp. 91–92, display two transformations for a strongly
regular elliptic stable class with trivial stabilizer character. The
indices $I$ correspond to rational conjugacy classes within it. The indices
$J$ correspond to the chosen equivalence classes of pairs consisting of an
elliptic endoscopic datum and a corresponding element, with chosen lifts.

`FiniteBlock` isolates a sufficient numerical criterion. Write $n_i>0$ for
the component indices and $r_j\ne 0$ for the determinant factors. One can
use a common $r_j=d(\theta^*)^{1/2}$ as in the displayed formulas. Let
$\Delta_{ji}\ne 0$ be the transfer factors. Assume $|I|=|J|$. For each
$i\ne k$, assume there is a permutation of $J$ under which the function
$j\mapsto\Delta_{ji}^{-1}\Delta_{jk}$ is multiplied by a constant
$a\ne 1$. For example, a nontrivial character times a fixed scalar has
this property under translation by an element where the character differs
from one. The existence of the required parametrization and permutations
for particular endoscopic data is a separate geometric input.

The linear equivalence `FiniteBlock.equiv` has forward and inverse formulas

$$
 y_j=\sum_{i\in I} r_j\Delta_{ji} n_i^{-1} x_i,\qquad
 x_i=\sum_{j\in J} n_i |I|^{-1} r_j^{-1}\Delta_{ji}^{-1} y_j.
$$

For distinct columns, permuting the sum of ratios fixes its value and
multiplies it by $a$, forcing it to vanish. In the product of the inverse
and forward matrices each determinant factor cancels, so these sums kill
all off-diagonal terms. On the diagonal each summand contributes
$|I|^{-1}$ after cancellation of the indices and factors. The existence
of a diagonal index guarantees $|I|>0$ there. Interchanging the finite
sums proves the left inverse identity. Equality of dimensions then gives
surjectivity, hence the right inverse identity as well.
