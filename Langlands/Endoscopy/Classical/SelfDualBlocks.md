# Labelled block subgroups and fixed points of a twisted inverse transpose

Let $R$ be a commutative ring and $\mathrm{lab}:\{0,\dots,N-1\}\to\mathbb Z$ a
labelling of the coordinates of $R^N$. This module describes the block
subgroups of $\mathrm{GL}_N(R)$ attached to the level sets of a monotone
labelling by matrix conditions on the labels. It then shows that the subgroups
cut out by a bilinear form whose Gram matrix reverses the labels inherit the
parabolic decomposition. The results are used for the classical groups
$\mathrm{Sp}_{2n}$, $\mathrm{SO}_{2n+1}$ and $\mathrm{SO}_{2n}$ in their
antidiagonal realization.

## Matrix conditions

For a matrix $X$ the module defines:

- `IsUpper lab X`: $X_{xy}=0$ when $\mathrm{lab}(y)<\mathrm{lab}(x)$;
- `IsLower lab X`: $X_{xy}=0$ when $\mathrm{lab}(x)<\mathrm{lab}(y)$;
- `IsBlockDiagonal lab X`: $X_{xy}=0$ when $\mathrm{lab}(x)\ne\mathrm{lab}(y)$;
- `IsUnitDiagonal lab X`: $X_{xy}=\delta_{xy}$ when $\mathrm{lab}(x)=\mathrm{lab}(y)$;
- `IsAntidiagonal lab X`: $X_{xy}\neq 0$ implies $\mathrm{lab}(y)=-\mathrm{lab}(x)$.

Transposition exchanges `IsUpper` and `IsLower` and keeps the other two
conditions. If $A$ and $B$ are antidiagonal, then $X\mapsto AXB$ exchanges the
upper and lower conditions and keeps block diagonality
(`isLower_mul_mul`, `isUpper_mul_mul`, `isBlockDiagonal_mul_mul`). It also keeps
unit diagonality when $AB=1$ (`isUnitDiagonal_mul_mul`). A matrix that is upper,
lower and unit diagonal is the identity (`eq_one_of_isUpper_of_isLower`). Unit
diagonal upper or lower matrices have determinant $1$ (`det_eq_one_of_isUpper`,
`det_eq_one_of_isLower`).

## Block subgroups of monotone labels

`shape lab` is the block shape `BlockShape.ofLabels lab` whose blocks are the
level sets of `lab`. For monotone `lab`, two coordinates lie in the same block
exactly when their labels agree (`coordinateBlock_eq_iff`), and blocks are
ordered by labels (`coordinateBlock_lt_iff`). The block subgroups of
$\mathrm{GL}_N(R)$ are then (`mem_parabolic_iff` and its companions):

| subgroup | condition on $g$ |
| --- | --- |
| `parabolic` $P$ | `IsUpper` |
| `oppositeParabolic` $\bar P$ | `IsLower` |
| `leviSubgroup` $M$ | `IsBlockDiagonal` |
| `unipotentSubgroup` $N$ | `IsUpper` and `IsUnitDiagonal` |
| `oppositeUnipotentSubgroup` $\bar N$ | `IsLower` and `IsUnitDiagonal` |

The `..._iff_coordinateBlock` lemmas state the same descriptions for an arbitrary
block shape in terms of `BlockShape.coordinateBlock`. Consequences:
$P\cap\bar N=1$ (`parabolic_inf_oppositeUnipotentSubgroup`), $M\cap N=1$
(`leviSubgroup_inf_unipotentSubgroup'`), and elements of $N$ and $\bar N$ have
determinant $1$.

## Label-reversing matrices and the twisted inverse transpose

`IsReversing lab w` says that $w$ and $w^{-1}$ are both antidiagonal. For such
$w$, conjugation $g\mapsto w^{-1}gw$ exchanges $P$ and $\bar P$ and $N$ and
$\bar N$, and keeps $M$. In particular
$w^{-1}gw\in\bar N\iff g\in N$
(`IsReversing.conj_mem_oppositeUnipotentSubgroup_iff`). The inverse transpose
$g\mapsto{}^tg^{-1}$ (`GeneralLinear.inverseTranspose`) also exchanges $P$ with
$\bar P$ and $N$ with $\bar N$, and keeps $M$.

For an invertible $J$, `twist J` is the endomorphism
$g\mapsto J^{-1}\,{}^tg^{-1}J$ of $\mathrm{GL}_N(R)$. Its fixed points are the
$g$ with ${}^tg\,J\,g=J$ (`twist_eq_self_iff`). If $J$ reverses the labels,
`twist J` preserves each of $P$, $M$, $N$ and $\bar N$ (`twist_mem_parabolic`
and its companions).

## Form groups

`IsFormGroup lab J G C` bundles the following hypotheses on a subgroup $G$ of
$\mathrm{GL}_N(R)$:

- `lab` is monotone and $J$ reverses it;
- $G=\{g\in C:{}^tgJg=J\}$, stated as
  $g\in G\iff \mathrm{twist}_J(g)=g\wedge g\in C$;
- $C$ contains $N$ and $\bar N$.

The subgroup $C$ adds the determinant condition of special orthogonal groups
and is all of $\mathrm{GL}_N(R)$ for symplectic groups. Under these
hypotheses, `factorClosed_of_fixed` from
`Langlands.Endoscopy.GenericIntertwining.CellCriteria` shows that $G$ is factor
closed for $(M,N)$ (`IsFormGroup.factorClosed_levi`) and for $(P,\bar N)$
(`IsFormGroup.factorClosed_cell`). Hence (`IsFormGroup.semidirect`) the
pullbacks of $P$, $M$ and $N$ to $G$ form a semidirect decomposition
$P_G=M_G\ltimes N_G$ (`Aubert.General.IsSemidirectDecomposition`).

## Source

The block-upper-triangular description of standard parabolic subgroups of
classical groups in an antidiagonal realization is standard. See for example
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.2 and
§1.8. The formulation through integer labels and the fixed-point criterion is
internal to the Library.
