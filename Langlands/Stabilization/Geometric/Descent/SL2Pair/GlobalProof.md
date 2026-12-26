# The restricted product for the split pair: proof

`restrictedProduct` proves `RestrictedProductStatement` from
`Langlands.Stabilization.Geometric.Descent.SL2Pair.Global`. Let $F$ be a
number field and $G=\mathrm{SL}_2\times\mathrm{SL}_2$ over $F$. A family of
local coefficient points $x_v\in G(F_v)$, one at every place, is the family
of projections of an adelic point exactly when $x_v\in G(\mathcal O_v)$ (the
subgroup `splitLevels`) for all but finitely many finite places $v$. The
proof expresses both conditions through the eight matrix entries of the
points.

## Matrix coordinates

For an $F$-algebra $A$, `pointMatrices F A` is the group isomorphism
\[
 G(A)\;\cong\;\mathrm{SL}_2(A)\times\mathrm{SL}_2(A)
\]
obtained from `productPointsEquiv` followed by
`SpecialLinear.affinePointsEquiv` in each factor. The regular functions
`firstEntry F i j` and `secondEntry F i j` on $G$ are the pullbacks of the
entry function `SpecialLinear.entrySection` along the first and second
projections. By `SpecialLinear.affinePointsEquiv_entry_evaluation`, the
$(i,j)$ entries of the two matrices of a point $x$ are the values of these
functions at $x$ under `affinePointEvaluation` (`pointMatrices_fst_apply`,
`pointMatrices_snd_apply`).

`testMatrices_fst_apply` and `testMatrices_snd_apply` describe in the same
way the matrices `testMatrices` of a point over a relative test scheme. With
them, `coordinates_coeffComparison` shows that for a field $L$ over $F$ the
coordinates `coordinates L` of the rational point `coeffComparison F L x` of
the product over $L$ are the matrices `pointMatrices F L x`: writing $x$ as
the image of a point under `baseChangeCoeffEquiv` and unfolding `changeIso`
through `comp_isoOfPoints_hom` and `changePoints`, both sides have the same
entries.

## The integrality criterion

`mem_level_iff`: let $R$ be a domain with fraction field $L$, an
$F$-algebra. A point $x\in G(L)$ lies in `level F L R` exactly when the eight
entries of `pointMatrices F L x` lie in the image of $R$. By
`coeffComparison_mem`, membership in `level` says that
`coeffComparison F L x` is the image under `changeSection R L` of an
$R$-point $s$.

- If so, `coordinates_changeSection` says that the coordinates of
  `changeSection R L s` are the images of the coordinates of $s$, so by
  `coordinates_coeffComparison` every entry of `pointMatrices F L x` comes
  from $R$.
- Conversely, choose preimages $a_{ij}$ and $b_{ij}$ in $R$ of the entries.
  Since $R\to L$ is injective and determinants commute with ring
  homomorphisms (`RingHom.map_det`), the matrices $(a_{ij})$ and $(b_{ij})$
  have determinant one. The $R$-point with these coordinates
  (`(coordinates R).symm`) maps under `changeSection R L` to
  `coeffComparison F L x`, as both have the same coordinates and
  `coordinates L` is injective.

`mem_splitLevels_iff`: at a finite place $v$, `splitLevels F v` is `level`
for the completion $F_v$ and its valuation ring $\mathcal O[F_v]$, and
`FiniteCompletion.mem_canonicalIntegers_iff` identifies the image of that
ring with `v.adicCompletionIntegers F`. Thus $x_v\in G(\mathcal O_v)$
exactly when the eight entries of its two matrices lie in $\mathcal O_v$.

## Adelic matrices

`adeleRing_ext` states that an adele is determined by its projections
`adeleProjection F i` at all places. `exists_adelic_matrix`: given
$P_v\in\mathrm{SL}_2(F_v)$ at every place, with entries in $\mathcal O_v$
for all but finitely many finite $v$, the matrix $M$ whose $(a,b)$ entry
has components $(P_v)_{ab}$ is a matrix of adeles: at the infinite places
its entries form a family of components, and at the finite places the
integrality condition makes them finite adeles. The projection of
$\det M$ at each place is $\det P_v=1$ by `RingHom.map_det`, so
$\det M=1$ by `adeleRing_ext`.

## The two directions

Suppose $y$ is an adelic point with projections $x_v$. For each regular
function $c$ on $G$, `eventually_atPlace_evaluation_mem` says that the value
of $c$ at the projection of $y$ lies in $\mathcal O_v$ for all but finitely
many finite $v$. Applied to the eight entry functions, and combined over the
finitely many indices by `Filter.eventually_all`, this shows that for all but
finitely many finite $v$ all entries of the matrices of $x_v$ are integral,
hence $x_v\in G(\mathcal O_v)$ by `mem_splitLevels_iff`.

Conversely, suppose $x_v\in G(\mathcal O_v)$ for all but finitely many
finite $v$. By `mem_splitLevels_iff` the entries of both matrices of $x_v$
are integral at those places, and `exists_adelic_matrix` gives adelic
matrices $M,N\in\mathrm{SL}_2(\mathbb A_F)$ whose projections are the first
and second matrices of $x_v$. Let $y$ be the adelic point with
`pointMatrices` equal to $(M,N)$. At each place $v$, `atPlace_evaluation`
says that the value of an entry function at the projection $y_v$ is the
projection of its value at $y$. Hence the matrices of $y_v$ are the
projections of $M$ and $N$, which are the matrices of $x_v$, and
$y_v=x_v$ because `pointMatrices` is injective.
