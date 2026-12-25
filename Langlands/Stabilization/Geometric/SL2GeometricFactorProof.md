# Computation for the determinant-one diagonal torus

`sl2GeometricFactor` proves `SL2GeometricFactor` in
`Langlands.Stabilization.Geometric.SL2GeometricFactor`. The calculation
specializes the place condition and reciprocal Weyl order in Arthur,
*A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`), pp. 23–24 and 41. The quotient
convention is that of Arthur, *On the transfer of distributions:
weighted orbital integrals*
(`arthur-1999-transfer-distributions-weighted-orbital-integrals`), p. 10.

## Relative heights

Let $b$ be a change of base and $i\colon M\to G$ a homomorphism.
Suppose that base change along $b$ is bijective on the rational
characters of $M$, and that the base change of $G$ has no nonzero
rational character. Then `projectRelative b i` is bijective
(`projectRelative_bijective_of_character_baseChange`):

* It is injective because each character of the base change of $M$
  comes from a character of $M$.
* To lift a height, compose it with the inverse of the character
  bijection. The lift is relative, that is, it annihilates the
  restrictions of the characters of the new ambient group, because that
  group's only character is zero.

For the diagonal torus, `Diagonalizable.isSplitTorus` with the identity
on its lattice and `IsSplitTorus.characterLattice_baseChange_bijective`
give the first hypothesis for every field extension $K/F$. For the
second, `SpecialLinear.isSimplyConnected` gives semisimplicity of
$\mathrm{SL}_2$ over $F$, `isSemisimpleFieldExtension` preserves it
over $K$, and `IsSemisimple.subsingleton_rationalCharacters` applies
over $K$. This is `sl2_projectRelative_bijective`. Applying it to each
completion $F_v$ makes the bijectivity clause of `mem_geometricPlaces`
always true. Only the finite-place condition remains, so
`sl2_geometricPlaces` identifies `geometricPlaces` with the finite
places of $V$.

## Normalizer

Over an arbitrary commutative ring, `mem_sl2Diagonal_iff` recognizes a
diagonal element by its two off-diagonal entries. For the reverse
implication, `diagonalUnit` takes the bottom right entry, whose inverse
is the top left entry. Conjugation by
$w=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$
exchanges the two off-diagonal entries up to sign, so $w$ normalizes
the subgroup (`weylMatrix_mem_sl2Normalizer`).

Over a field of characteristic zero, let
$g=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ normalize
the subgroup. Conjugating $\operatorname{diag}(1/2,2)$ by $g$
gives off-diagonal entries $3ab/2$ and $-3cd/2$. Both vanish because
the conjugate is diagonal, so $ab=0$ and $cd=0$. Since $ad-bc=1$, no
column of $g$ is zero. Hence either $b=c=0$ or $a=d=0$. In the case
$a=d=0$ the product $gw$ is diagonal.

These vanishing conditions survive every ring homomorphism
$F\to A$, which gives `sl2_normalizer_map`. If $b=c=0$, the image of
$g$ is diagonal, so it lies in the subgroup and hence in its
normalizer. If $a=d=0$, the image of $g$ times $w$ is diagonal. Then
the image of $g$ is that product times $w^{-1}$. Both factors normalize
the diagonal subgroup, so the image of $g$ does too.

Finally $w$ is not diagonal. By the two cases above, every element of
the normalizer is either diagonal or becomes diagonal after
multiplication by $w$. Then
`Subgroup.relIndex_eq_two_iff_exists_notMem_and` gives relative index
two (`sl2WeylOrder_eq_two`). Its reciprocal in $\mathbb C$ is the
coefficient $1/2$.
