# Classical coroots in the defining matrix representation

`splitMatrix` is diagonal with the integer exponents of `ClassicalTits.torus`
mapped to the coefficient field through $\mathbb R$. These are the
entries obtained by differentiating the cocharacter along $t\mapsto e^t$
at zero. The definition uses the exponents directly.

`SplitMatrices L S` asks for these matrices to belong to the split part
of the pair $S$ on the integral split centre of $L$. Its `eval` map
extends this assignment by zero to the whole lattice.

`ClassicalEntries` lists the positions that must occur in the real Lie
algebra. Write $\bar j$ for the reflected position and $z$ for the middle
position in odd dimension. For $i<j$ in the first half (all coordinates
in the linear case), `SplitMatrices.readsRoots` uses the following table.
The last two rows use a single index $i$.

| Coroot | Kind | Entry | Diagonal difference at $y$ | Scale |
|---|---|---|---|---|
| $e_i-e_j$ | all | $(i,j)$ | $y_i-y_j$ | $1$ |
| $e_i+e_j$ | nonlinear | $(i,\bar j)$ | $y_i+y_j$ | $1$ |
| $2e_i$ | odd orthogonal | $(i,z)$ | $y_i$ | $1/2$ |
| $e_i$ | symplectic | $(i,\bar i)$ | $2y_i$ | $2$ |

This is a direct calculation from `Coroot.positive_iff` and the formulas
for `exponent` at left, reflected and middle coordinates. `ReadsRoots.of_entries`
then supplies a restricted Lie root for each nonzero restriction. The
assumptions concern occurring entries and split membership only.
