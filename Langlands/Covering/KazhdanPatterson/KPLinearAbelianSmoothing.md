# Trace class on a subspace with commuting translations

`KPRankTwoResidualCommutativityStatement` asks that for every number field
$F$, the adelic right translations of $\mathrm{GL}_2$ commute on the
residual space `kpResidualSpace` of the canonical quotient, using
`parabolicDynamic` for cuspidality. This condition would follow from a
decomposition into characters of the determinant. The condition itself
requires only commutation and is a hypothesis in the application below.

## Uniform evaluation

`kpCanonical_traceClass_of_commuting` applies to the canonical quotient of
a connected reductive group with the given finiteness and affineness
assumptions. Take a closed invariant subspace $P$ on which the right
translations commute. For a continuous compactly supported weight $f$,
`exists_canonicalConvolutionKernel` gives a continuous family $v(x)$ of
kernel vectors. For $z\in P$, the continuous function
$u_z(x)=\langle v(x),z\rangle$ represents the integrated action $R(f)z$.

On $P$, $R(a)$ commutes with $R(f)$ by integration. This gives
$u_z(xa)=u_{R(a)z}(x)$ almost everywhere on the quotient. Both sides
are continuous and left invariant under the rational and positive
split-centre subgroup, so `eq_of_ae_eq_out` gives equality everywhere.
Taking $x=1$ now yields

$$ |u_z(a)| \leq \|v(1)\|\,\|R(a)z\| = \|v(1)\|\,\|z\|. $$

Thus the evaluation functionals restricted to $P$ are uniformly bounded.
The canonical quotient has finite measure, so `hilbertSchmidtUniformEvaluation`
proves that the integrated action on $P$ is Hilbert–Schmidt. The inclusion
of $P$ into the ambient space preserves norms.

## Smooth tests and the rank-two application

Adelic Dixmier–Malliavin factorization writes a smooth adelic test as a
finite sum of convolutions of compactly supported continuous weights.
The restricted integrated action carries each convolution to a product of
two Hilbert–Schmidt operators. Their finite sum is trace class and equals
the compression by invariance of $P$.

`kpRankTwoFixedLevelTraceClass_of_commuting` applies this result to the
residual subspace and the smooth level tensors. Under the stated
commutation hypothesis the residual criterion of `KPLinearResidualTrace`
then gives the full fixed-level trace-class assertion.
