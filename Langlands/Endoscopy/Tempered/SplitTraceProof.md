# Triangular reduction for symplectic and odd orthogonal groups

`Langlands.Endoscopy.SplitBC.splitTrace` proves
`Langlands.Endoscopy.SplitBC.SplitTraceStatement`: over a field of
characteristic zero, the trace form $\beta(X,Y)=\operatorname{tr}(XY)$ on the
Lie algebra of $\mathrm{Sp}_{2n}$ or $\mathrm{SO}_{2n+1}$, in the antidiagonal
model of Appendix A.3, satisfies `TraceCartan.Realizes` for the Cartan data
`CartanLines.split n`. This is the matrix calculation behind the symplectic
and odd orthogonal cases of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5,
pp. 190–191: the unipotent radical and its opposite pair to hyperbolic planes,
and on the diagonal torus $\beta(X,Y)=2(X_1Y_1+\dots+X_nY_n)$.

## Symmetry and nondegeneracy

Write $i^*$ for the reversed index and $s_i=J_{i,i^*}$ for the sign on the
antidiagonal of the Gram matrix `gram`. Define
$A^\dagger_{ij}=s_i s_j A_{j^*,i^*}$. Evaluating
$X^{\mathsf T}J+JX$ at $(j,i^*)$ shows that the equation of `lieSpace` is
equivalent to $X+X^\dagger=0$ (`mem`). Reversing the index negates every sign
in the symplectic case and fixes the signs in the odd orthogonal case
(`sign_rev`); hence $A^{\dagger\dagger}=A$ and $A-A^\dagger$ lies in
`lieSpace` for every matrix $A$ (`skew`). For $A=E_{ji}$ one has
$A^\dagger=s_is_jE_{i^*j^*}$ (`adj_single`), so
$\beta(X,A-A^\dagger)=X_{ij}-s_is_jX_{j^*i^*}=2X_{ij}$ for $X$ in the Lie
algebra. This proves left nondegeneracy (`sep`); cyclicity of the trace gives
symmetry.

## Triangular decomposition

The diagonal entries of $X$ are opposite at reversed indices, and the middle
entry vanishes in odd size. Extending an $n$-tuple $x$ by zero and
subtracting its reversal (`diag`) produces exactly these diagonals, and the
first $n$ diagonal entries recover $x$ (`diag_row`, `read_diag`). The
reflection $(i,j)\mapsto(j^*,i^*)$ preserves each of the two strict
triangles, so projecting onto either triangle preserves the Lie equation
(`project`). Let $U$ and $W$ be the strictly upper and strictly lower
triangular parts of the Lie algebra (`strict`). Adding a toral diagonal and
these two parts defines a linear map (`assemble`). It is injective by reading
the entries on the three disjoint regions, and surjective by the diagonal
reconstruction and the two projections; `coords` is the resulting linear
equivalence.

## The trace pairings

Every term $X_{ij}Y_{ji}$ of $\operatorname{tr}(XY)$ vanishes when $X$ is
strictly upper and $Y$ upper triangular, and when $X$ is strictly lower and
$Y$ lower triangular (`upper_pair`, `lower_pair`). For two toral diagonals,
summing over the first $n$ positions and then over their reversals gives
$2\sum_i x_iy_i$ (`diag_trace`), which is `TraceCartan.pairing 1` on the
plain block. These are the hypotheses of `TraceCartan.Realizes.blocks` with
$n$ plain coordinates and no quadratic or trace-zero coordinates.
