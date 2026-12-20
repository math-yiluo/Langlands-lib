# From mass one on the largest compact subgroup to reduction measure

`compactLieMeasure` proves [CompactLieMeasureStatement](CompactLieMeasure.md).
Let $T$ be the common torus, $P$ its positive subgroup and $K$ its rational
common norm kernel. For a reduction Haar measure $dt$ in the character chart
$e$, [reductionHaar](ReductionHaarProof.md) gives
$$
  h = dt(K) = [K:P]\,\operatorname{reductionMass}(e)>0.
$$
Indeed, $K$ is compact and contains every compact subgroup of $T(F)$.
It contains $P$, an open subgroup, so $K$ is open as well. Both the index
and the prescribed mass of $P$ are positive.

## The unique standard family

The auxiliary lemma `compact_normalization_iff` applies to a topological
group isomorphism $f:G\to H$ when the largest compact subgroup $K$ of $G$
is open. The image $f(K)$ is compact. It contains every compact
subgroup of $H$ since the inverse image of such a subgroup under $f$ is
a compact subgroup of $G$. Thus any largest compact subgroup of $H$ equals
$f(K)$.

Suppose a Haar measure on $H$ gives $f(K)$ mass one. Pushing it forward
by $f^{-1}$ gives a Haar measure on $G$ of mass one on $K$. The set $K$
is compact with nonempty interior, so `haarMeasure_unique` on the second
countable locally compact Hausdorff group $G$ identifies this measure
with the given Haar measure of mass one on $K$. Pushing forward by $f$
recovers the original measure. Conversely a pushforward by $f$ preserves
the specified mass.

Apply this lemma with $G=T(F)$ and with $f_c$ the identification of
$T(F)$ with the stabilizer at class $c$. Since $h>0$, the measure
$h^{-1}dt$ is Haar and gives $K$ mass one. Thus `m.Standard` holds
exactly when every stabilizer measure is $(f_c)_*(h^{-1}dt)$.
Choose a reduction measure using `reductionHaar`. For the normalized
measure, [torusLieMeasure](TorusLieMeasureProof.md) supplies a unique
compatible family $m$, including its quotient measures. The equivalence
then gives existence and uniqueness among all standard families.

## Facet terms and weighted sums

Let $n$ be induced by $dt$. Apply the scaling clause of `torusLieMeasure`
to $m$ and $n$ with $h\,(h^{-1}dt)=dt$. Pushforward commutes with this
scaling, and the quotient integral formula gives the reciprocal scaling
on the left quotient. Thus for every $c$,
$$
 n.dt_c=h\,m.dt_c,\qquad n.\nu_c=h^{-1}m.\nu_c.
$$
For $a>0$, [facetTerm_eq](FacetComparison.md) cancels the ambient factor
$a$ against the inverse factor in the facet test. Applying
`integral_smul_nnreal_measure` on the quotient gives the second equality
in
$$
 D.\mathrm{facetTerm}(m,a,h,c)
 =h^{-1}D.\mathrm{unitTerm}(m,c)
 =D.\mathrm{unitTerm}(n,c).
$$
The real measure defining the weight stays fixed. For arbitrary complex
class weights $w$, [LieSumData.value_scale](StableMeasureProof.md) gives
$D.\mathrm{value}(n,w)=h^{-1}D.\mathrm{value}(m,w)$.

`LieSumData.FacetComparison.to_reduction` starts with a facet comparison
over two fields in the mass-one conventions. The initial class factors
are positive and agree for each matched pair, so `FacetComparison.unitTerm_eq`
cancels them. If the two compact volumes in the reduction conventions
agree, the change to reduction measures multiplies both unit terms by
the same reciprocal. This gives a facet comparison with class factors one.

## Stable towers

`TorusLieTower.standard_facetTerm` specializes the single-class identity
to a node, using the Hausdorff, regularity and right-invariance hypotheses
at that node. For `TorusLieTower.standard_scale`, take the families
witnessing `TorusLieTower.Evaluates` at $dt$. At every node, the same
torus supplies the same multiplier $h$ on all stabilizer measures.
Consequently [stableMeasure](StableMeasureProof.md) gives the factor
$h^{-1}$ on the entire recursion, including its proper subtractions.

For two compatible tori at a good prime,
`TorusLieTower.paired_standard_iff` compares paired Haar measures with
independent mass-one normalizations. Write $a_i=[K_i:P_i]$ on side $i$.
By [pairedReductionHaar](PairedReductionHaarProof.md) the reduction
measures give the two positive subgroups the same mass $w$, so $h_i=a_iw$.
Let $S_1,S_2$ be the stable values at any two nodes in the mass-one
conventions. By [pairedStableNormalization](PairedStableNormalizationProof.md),
the identity with coefficient $C$ for a matching pair of Haar measures is
equivalent to the identity for the reduction measures. Using `standard_scale`
and then `compact_index_scale_iff` yields
$$
 (a_1w)^{-1}S_1=C(a_2w)^{-1}S_2
 \quad\Longleftrightarrow\quad S_1=C\frac{a_1}{a_2}S_2.
$$
Only positive indices and masses are cancelled. The equivalence also
holds for vanishing stable values and for $C=0$.
