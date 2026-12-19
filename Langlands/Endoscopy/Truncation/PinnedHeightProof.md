# The minimal adelic height under pinned inverse transpose

`Langlands.Endoscopy.Truncation.pinnedHeight` proves
[`PinnedHeightStatement`](PinnedHeight.md) for every number field $F$ and every
$n\in\mathbb N$. Let $D$ be the diagonal torus of $\mathrm{GL}_n$ and $P_0$
the upper minimal parabolic selected by `upperCocharacter F n`. Write $\theta$
for the action on adelic points of an automorphism satisfying `IsPinned`.
Take an Iwasawa compact $K$ for $P_0$ such that $\theta(K)\subseteq K$ and
assume that restriction from $P_0$ to $D$ is bijective on the real spans of rational characters.
With these data, `ArthurTruncation.height` satisfies

$$
 H_{0,K}(\theta x)=\sigma H_{0,K}(x),\qquad \sigma=-w_0,
$$

where $w_0$ reverses the coordinates. The equality holds in the full space
$\mathbb R\otimes_{\mathbb Z} X_*(D)$, including the central direction.

## Reduction to the diagonal

By `IsIwasawaCompact.exists_eq`, write $x=bk$ with $b$ in the image of
$P_0(\mathbb A_F)$ and $k\in K$. Right invariance (`height_mul_right`) removes
$k$ and $\theta k$ from the two heights. The singleton block shape has $n$
blocks, so its set of interior edges has cardinality $n-n=0$. Thus its standard
index is the empty set of simple roots. The adelic block comparisons of
[`GeneralLinearStandardParabolicFamily`](../../Global/GeneralLinearStandardParabolicFamily.md)
and the [singleton block identities](../../Group/GL/SingletonBlocks.md) give
the two implications needed here. The matrix of $b$ is upper triangular
(`upper_of_minimal`), and every upper unitriangular matrix belongs to the
adelic points of the minimal unipotent radical (`radical_of_unitriangular`).

Let $d_j$ be the diagonal entries of $b$. The construction `diagonalUnit`
exhibits each as an idele with inverse $(b^{-1})_{jj}$. The point
`torusPoint` with coordinates $d_j$ maps to $a=\operatorname{diag}(d_j)$ by
`affinePointsEquiv_comp_diagonalTorus`. Now $ba^{-1}$ is unitriangular by
`isUnitriangular_mul_diagonal`. Applying `Idempotence.height_radical_mul`
to $(ba^{-1})a$ gives $H_{0,K}(b)=H_{0,K}(a)$ in `height_upper`.

For a character $\chi$ of $D$ write $m_j$ for its integer coordinates under
`characterCoordEquiv`. The lemma `torusPoint_value` uses
`characterValue_characterLatticeEquiv_symm` and reindexes the product from
`ULift (Fin n)` to `Fin n`. Hence `eval_height_torus` gives the formula
proved in `eval_height_upper`,

$$
 \langle\chi,H_{0,K}(b)\rangle
 =\log\left|\prod_j d_j^{m_j}\right|_{\mathbb A_F},
$$

with the normalized idele absolute value `IdeleAbsoluteValue.full F`.

## Reversal and inversion

Write $r(j)=n-1-j$ with indices starting at zero. By `adelicPointsIso_pinned`,
entry $(i,j)$ of $\theta b$ is $(-1)^i(b^{-1})_{r(j),r(i)}(-1)^j$.
For $i>j$ we have $r(j)>r(i)$, so this entry vanishes by upper triangularity
of $b^{-1}$. On the diagonal the signs cancel, giving $d_{r(j)}^{-1}$.
Thus `height_pinned_upper` can apply the height formula to both matrices.
Reindexing by `Fin.revPerm` gives the equality of ideles

$$
 \prod_j (d_{r(j)}^{-1})^{m_j}=\prod_j d_j^{-m_{r(j)}}.
$$

By [`reverseCharacter_coord`](PinnedReversal.md) the exponents on the right
are the coordinates of `reverseCharacter F n χ`. Involutivity of this action
and `eval_reverseParameter` identify the resulting log norm with
$\langle\chi,\sigma H_{0,K}(b)\rangle$. Since $\chi$ was arbitrary,
`parameter_ext` gives the asserted equality. This calculation also covers
rank zero, where both products are empty.
