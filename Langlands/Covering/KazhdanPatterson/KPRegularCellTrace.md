# Mass and trace of a regular cell

For a diagonal tuple $a$ and an endomorphism $A$, `kpNormalizedCellTrace` is
$\delta(a)^{-1/2}\operatorname{tr}(A)$ for the upper triangular modulus.
When the multiplicative valuations of $a$ strictly increase, the block
Weyl discriminant formula with singleton blocks gives the inverse modulus.
Taking nonnegative square roots gives `kpCellDiagonal_weyl` and hence
`kpNormalizedCellTrace_eq`.

Let $I$ be the compact open subgroup with diagonal reduction. For a strict
$a$, `kpRegularCell_index` computes the number of right cosets in the
double coset as $\delta(a)^{-1}$. Indeed the contraction from
`KPRegularCellContraction` identifies the index with the reciprocal of the
Haar modulus on the unipotent radical by
`closedNormalizerCharacter_mul_iwahoriIndex`. The linear modulus formula
identifies this character with the Levi modulus. For the lifted subgroup,
`kpCoveredRegularCell_index` applies the same argument with
`kpParabolicTriple_modulus` and the projected diagonal $a^n$. This uses
$n$ nonzero in the field and prime to the residue characteristic and a
splitting whose domain contains $I$.

For an admissible representation, `distribution_kpCell_of_index` specializes
`distribution_kpContractingTest_jacquet` to exponent one and cancels the
nonzero subgroup mass and square root of the index. Thus `kpRegularCell_trace`
gives the mass of $I$ times the normalized trace of the diagonal on the
Jacquet module fixed by the integral diagonal. On a representation with
kernel character $\varepsilon$, `kpProjectedRegularCell_trace` gives the
mass of the lifted subgroup times the normalized trace of the power lift
at $a^n$, with a further factor $|\mu_n(F)|$. This last factor follows
from `distribution_antiGenuineProjection` because the projection uses a
sum over the kernel with counting measure.
