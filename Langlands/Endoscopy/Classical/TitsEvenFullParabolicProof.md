# Parabolic decompositions of the full even orthogonal group

`Langlands.Endoscopy.ClassicalTits.Even.fullParabolicStatement` proves
[`FullParabolicStatement`](TitsEvenFull.md). For each prime $p$, each
$p$-adic field $F$, $m\geq 0$, $d\in F^\times$ and each standard flag $s$,
every element of `fullP s` has a unique factorization $an$ with
$a$ in `fullM s` and $n$ in `fullN s`. The latter subgroup is normal
in `fullP s` and closed in `fullPoints m d`.

## The form in flag coordinates

Put $G=$ `fullPoints m d`, $J=$ `gramUnit m d` and
$\theta_J(x)=J^{-1}(x^{-1})^{\mathsf T}J$. The equation
$x^{\mathsf T}Jx=J$ is equivalent to $\theta_J(x)=x$
(`fullPoints.mem_iff_twist`). This tests membership in $G$ on both
determinant components.

Take $t=$ `stableFlag s`, which erases the wing if the last cut equals $m$.
The three subgroups in the statement use the same basis $B=$ `basis t` and
the same block labels $\ell=$ `SplitBC.cutLabel .sp (cells t)`. For any
flag $t$, the [matrix model](EvenOrthogonalMatrixModel.md) gives
$J_t=B^{\mathsf T}JB=$ `flagGram t` by `transportedGram_basis`. The identity

$$\theta_J(BxB^{-1})=B\theta_{J_t}(x)B^{-1}$$

from `twist_conj` identifies $B^{-1}GB$ with the fixed points of
$\theta_{J_t}$. The labels are monotone and `flagGram_isReversing` says
that $J_t$ and its inverse pair only opposite labels. These facts give
`fullIsFormGroup` with the whole general linear group as the auxiliary
subgroup in [`SelfDualBlocks.IsFormGroup`](SelfDualBlocks.md).

## Restricting the block decomposition

Let $P_0,M_0,N_0$ be the block upper triangular, block diagonal and upper
block unitriangular groups for $\ell$ in the ambient general linear group.
Inverse transpose exchanges the upper and lower radicals, and conjugating
by the label-reversing matrix exchanges them again. Both operations preserve
$M_0$. Thus $\theta_{J_t}$ preserves $M_0$ and $N_0$. If $an$ with
$a\in M_0$, $n\in N_0$ is fixed, then

$$a^{-1}\theta_{J_t}(a)=n\theta_{J_t}(n)^{-1}\in M_0\cap N_0=\{1\}.$$

Both factors are fixed. This is the argument in
`IsFormGroup.factorClosed_levi`. The lemma `factorClosed_conj` transports
it by $B$. Now `CellCriteria.semidirect_comap` restricts the conjugate of
the ambient decomposition $P_0=M_0N_0$ to $G$. Normality and trivial
intersection pass to these subgroups, and the fixed-factor argument gives
surjectivity of multiplication.

Finally, $N_0$ is closed by `isClosed_unipotentSubgroup`. Conjugation
preserves closedness, and `fullN s` is the inverse image of $BN_0B^{-1}$
under the continuous inclusion of $G$ into the general linear group.

The convention for $P=MN$ in the full group comes from Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §1.2, pp. 16–17
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The proof works directly with the matrix subgroups of `TitsEvenFull`.
Their comparison with the rational flag model is the separate
`FullComparisonStatement`.
