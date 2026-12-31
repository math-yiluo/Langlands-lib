# The Fourier density of one regular orbital integral

Fix a regular semisimple $x$. Suppose $\theta$ is locally constant at every
regular point and represents $f\mapsto J_x(\widehat f)$ on tests supported in
the regular locus. Write $d(z)=|D(z)|^{1/2}$ and
$\ell(z)=\max(1,-\log |D(z)|)$, using the residue-normalized absolute value.
The theorem `orbitDensityBound` gives, for each compact $L$, a constant $c>0$
and a natural number $n$ such that
$$
d(z)|\theta(z)|\le c\,\ell(z)^n
\qquad (z\in L\text{ regular}).
$$
The compact set may meet the singular locus. The proof uses the kernel's
self-dual measure and the given coherent family of orbital measures.

The Lean proof applies
[`OrbitDensityBoundReduction.orbitDensityBoundReduction`](OrbitDensityBoundReductionProof.md)
to six results. [Howe finiteness](../LieTrace/OrbitalHoweProof.md)
(`LieTrace.orbitalHowe`) and [ordinary orbital integral estimates](OrbitalsProof.md)
(`OrbitalsProof.orbitals`) give a single neighborhood of $x$ on which
$J_y(\widehat f)=J_x(\widehat f)$ for all tests supported in a fixed compact
open additive subgroup containing $L$. This allows averaging in $y$ against
one fixed test of integral one.

For regular $z\in L$ the reduction tests $\theta$ where it is constant near
$z$. [Fourier localization](OrbitFourierLocalizationProof.md)
(`OrbitPhase.orbitFourierLocalization`) replaces this test without changing
the orbital values used in the average. It bounds the logarithmic size of
the contributing orbit points in terms of $\ell(z)$.
[`regularOrbitHeight`](RegularOrbitHeightProof.md) then bounds the height of
a representative of each contributing coset. On these cosets the weight from
[`regularTorusCutoff`](RegularTorusCutoffProof.md) has torus integral one,
so the quotient integral unfolds to a compactly supported group integral.

After interchanging the tests and inverting the group variable,
[`regularTorusGrowth`](RegularTorusGrowthProof.md) bounds the new torus
averages. Ordinary orbital boundedness now applies to the absolute value of
the Fourier transform of the fixed averaging test. The replacement test has
$L^1$ norm at most one and is supported where the discriminant factor equals
$d(z)$. Thus the four successive polynomial estimates give the stated
bound uniformly in $z$.
