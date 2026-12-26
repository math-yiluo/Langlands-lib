# Reduction to homogeneous matrices

`Langlands.Endoscopy.Tempered.weightFiltration` proves
`WeightFiltrationStatement`. For a finite set $s$ of integers, say that
$z$ is supported in $s$ when it sends each $W_i$ into the sum of the
$W_j$ with $j-i\in s$. The differences of integer eigenvalues give such
a finite set. For $z$ of filtration at least $k$ we can restrict the
differences to those at least $k$.

The matrix $D_a z=[h,z]-az$ is supported in $s\setminus\{a\}$, by evaluating
on each $W_i$ and expanding the image into eigenspaces. For distinct $a,b$
in $s$, recover $z$ as $(D_a z-D_b z)/(b-a)$. This gives an induction
principle for proving a linear property on matrices subject to conditions
stable under $D_a$. Empty support forces zero, and singleton support in
degree $a$ forces $[h,z]=az$. A homogeneous matrix in degree $a$ raises
weights by $a$.

By cyclicity of trace, $[h,-]$ is skew for the trace pairing. Homogeneous
matrices with degrees of nonzero sum therefore pair to zero. Applying the
induction in both arguments shows that $L_k$ annihilates $L_{1-k}$.
Conversely, vanishing against homogeneous tests of degrees at least $1-k$
is stable under $D_a$. For a homogeneous matrix satisfying this condition,
either its degree is at least $k$, or it also pairs to zero with every
homogeneous test of lower degree. In the latter case induction on the test
and nondegeneracy on $L$ force the matrix to vanish.

Finally, apply the same induction in degrees at least $k>0$ to membership
in $[x,L_{k-2}]$. The assumed homogeneous lifts have degrees at least
$k-2$, and their linear combinations give the required lifts.
