# Induction on the transfer image

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.15, (1), p. 258, deduce induction for the descended integral
from the individual formulas of II.1.14(i). `EndoscopicInductionLaws`
expresses this deduction as an identity of distributions on the tests of $G$.

The finite families `E` and `D` index transfer to $R$ and $M$. The subspaces
`U` and `V` specify the allowed distributions on the endoscopic spaces.
For each source index $i$, `j i` chooses a target datum and `c' i` is the
corresponding constant term on endoscopic tests. Distinct indices may use
different embeddings into the same target. The other constant terms are
`c` from $M$ to $R$ and `f l` from $G$ to $L$. Their transposes act on
distributions. The coefficient is `descentD` for the indicated real subspaces.

Assume the transfer kernels are killed by the weighted sums for $G$ and each
$L$, the endoscopic inductions preserve the chosen subspaces, the square of
test maps commutes, and the individual weighted integrals `I` and `J` satisfy
II.1.14(i). Then for $\gamma$ in the image of the transfer sum to $R$, the
induced distribution belongs to the transfer image at $M$ and

$$
I_M^{G,\mathcal E}(\gamma^M) =
\sum_L d_R^G(M,L) f_L^* I_R^{L,\mathcal E}(\gamma).
$$

The image assertions ensure that both sides use only the canonical restrictions
of `endoscopicIntegral`. Applying this to all geometric distributions requires
surjectivity onto that space as in I.5.7. The choice of data, the commutative
square and the individual formulas are inputs to this implication.
