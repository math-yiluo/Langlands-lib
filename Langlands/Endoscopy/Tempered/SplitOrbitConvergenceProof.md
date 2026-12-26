# Convergence on the split principal nilpotent orbit

`Langlands.Endoscopy.SplitBC.splitOrbitConvergence` proves
`SplitOrbitConvergenceStatement` using `Tempered.linearOrbitConvergence`.
For the principal element $Y$ with all simple coefficients nonzero, it
gives absolute convergence on Schwartz–Bruhat tests and a distribution
realizing the integral on $G_Y\backslash G$. It keeps the supplied
compatible quotient measure throughout.

## A compact quotient

Take every cut from $1$ to $n$. Counting the cuts gives strictly increasing
coordinate labels, so the opposite parabolic $P$ consists precisely of
the lower triangular elements of $G$. It is closed. The Iwasawa theorem
for the standard parabolic gives a compact set $B$ such that every $wg$
equals $ay$ with $a$ in the standard parabolic and $y\in B$. Here $w$ is
the long representative. Since $w^{-1}aw\in P$, the image of $w^{-1}B$
covers $P\backslash G$. Equality with the canonical field topology
transports compactness to the supplied topology.

## A determinant on the strictly lower triangular subspace

Write $W$ for the lower triangular part of the Lie algebra and $V$ for
the kernel of the diagonal on $W$. These are closed subspaces. The lower
triangular matrices form a closed subalgebra. By `subalgebraChart`, the
matrix exponential chart from `splitExponential` restricts to a chart
from $W$ to $P$ at the identity. Thus `exponentialModulus` computes the
modular character at $g\in P$ as the absolute determinant of conjugation
on $W$. Diagonal entries multiply under triangular matrix products, so
conjugation fixes the diagonal. The quotient $W/V$ therefore contributes
factor one by `det_eq_of_sub_mem`. The modular character is exactly the
absolute determinant of conjugation on $V$.

## An open part of the orbit

`Principal.opposite_shift` puts $Y$ in $V$ and `splitCentralizer` gives
its maximal nilpotence index. The transpose of every element of $V$ is
strictly upper triangular, hence nilpotent by `Pinned.upper_nil`.
Consequently the local section from `splitOrbitOpen` puts an entire
neighborhood of $Y$ in $V$ inside the orbit. The continuous adjoint
action, the closed inclusion of $V$, this neighborhood, and the
calculation for $P$ supply the hypotheses of the linear convergence
criterion. The argument also applies to the zero rank cases.
