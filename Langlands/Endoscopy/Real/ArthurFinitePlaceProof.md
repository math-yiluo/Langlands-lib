# The finite centralizer alternative at an auxiliary place

`Langlands.Endoscopy.Real.arthurFinitePlace` proves
[`ArthurFinitePlaceStatement`](ArthurFinitePlace.md). Given the character
bound, a localization of degree $N>1$ with finite centralizer has only
orthogonal fixed lines, with distinct characters of square one, and
$N=2$ or $N=3$.

## Scaling a pair of coordinates

Write $p$ for the mate involution in `Coordinates`. Suppose $p(i)\ne i$.
For any nonzero $t\in\mathbb C$, `exists_pair_scaling` takes $f(i)=t$ and
$f(j)=1$ for $j\ne i$, then forms the diagonal matrix $g$ with entries

$$
d_j=\frac{f(j)}{f(p(j))}.
$$

The determinant is one because $p$ permutes the factors in the denominator
of the product. The matrix preserves the two parts and commutes with each
`image x` by diagonality. In $g^{\mathsf T} B g$ the entry $B_{jk}$ of the
Gram matrix is multiplied by $d_j d_k$. This factor is one for $k=p(j)$
since $p^2=1$, and all other entries of that row of $B$ vanish.
Thus $g$ belongs to the centralizer and has $g_{ii}=t$.

If the centralizer is finite, `residual_of_finite` chooses a complex number
outside the finite set of values of $g_{ii}$ together with zero. The scaling
construction gives a contradiction, so every coordinate is fixed. A fixed
symplectic coordinate would have $w_i=-w_i$, impossible for a nonzero complex
weight. Maximality now makes the character list injective. Duality gives
$\chi_i(x)=\chi_i(x)^{-1}$, hence $\chi_i(x)^2=1$. These are precisely the
conditions of `Coordinates.Residual`.

## Applying the character bound

`mem_expand_once` unfolds membership in `expand` and `localize` using
`Multiset.mem_bind` and `Multiset.mem_map`. An entry is witnessed by a global
block and a coordinate of its localization. By `Multiset.mem_dedup`, the same
witnesses work after removing repeated **global** blocks and conversely.
This preserves membership even when different blocks have the same local
image. Their contributions to the ramification count remain separate.

By `Localization.full` every coordinate character therefore belongs to the
expansion to which `Localization.sparse` applies. The hypothesis
`ArthurCharacterBoundStatement` gives $N\le 3$. Together with $1<N$ this
leaves exactly the two stated degrees.

This is the finite-centralizer step in Arthur, *The Endoscopic Classification
of Representations*, Proposition 6.3.1(ii), p. 321, and the proof of Lemma
6.6.3, p. 358, used in AGIKMS, Appendix E.3, proof of Lemma E.3.1,
pp. 198–199. See the [statement page](ArthurFinitePlace.md#sources) for the
editions and source identifiers. The character bound is an explicit premise.
The globalization and the character identity lie outside this result.
