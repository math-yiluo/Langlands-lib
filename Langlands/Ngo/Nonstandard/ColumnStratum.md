# One lisse stratum for the local columns

This criterion for the support comparison in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Proposition 7.7.4, derives the lissity part of
`HasLocalColumns.of_simples` from one restriction of the total complex.
Use bounded constructible complexes for a prime $\ell$.

`columnPullPair` identifies ordinary cohomology after a composite pullback
with ordinary cohomology after successive pullbacks. The comparison uses
`pullOrdinaryIso` and composition of inverse images of module objects.
For a nonempty reduced scheme $V$ of finite type over a perfect field and
a map $i:V\to X$, `exists_columnStratum` applies `genericLissity` to
$i^*C$. It gives a smooth irreducible affine open $W$ of some relative
dimension with lisse ordinary cohomology for the pullback of $C$ along
$W\to X$. If $V$ is irreducible, this open is dense.

For `HasLocalColumns.of_stratum` take $g:Y\to X$ and an open immersion
$j:U\to Y$, with Noetherian underlying spaces on $X,Y,U$. Assume the
heart on $Y$ has finite biproducts. Use a middle cut and length induction
on $X$, a retract $C$ of an object with split perverse degrees, a
perverse sum for $C$, and its chosen support summand $B$ labelled by $Z$.
Take $U$ regular, irreducible, quasi-compact and locally Noetherian of
dimension $d$, with a map to a field spectrum and generic point mapping
to $t$. Assume $j^*$ preserves the heart, with a specified intermediate
extension, and $-k+n=-d$.

Suppose $g j$ factors through a map to $X$ on which $C$ has lisse
ordinary cohomology, for example the map from $W$ above. The map to $X$
need not be an open immersion. `columnLisse_square` gives lissity of
$j^*g^*C$ by pullback of locally free modules. The factorization is an
input. For each simple retract $T$ of a perverse degree of $C$ with
closed support exactly $Z$, suppose $g^*T[-n]$ is
`IsBoundaryFreePerverse` for the restriction functor. This means it is
isomorphic to a perverse object having no nonzero subobject or quotient
killed by restriction.

In degree $m$, the shifted object $T[-m]$ is a retract of $C$ by the
perverse sum. After restriction, local freeness passes to retracts via
the equivalence with adic sheaves. Shifts reindex ordinary cohomology,
so `columnLisse_summand` cancels the shift by $-m$. Shifting again by
$-n$ and transporting through the defining isomorphism gives lissity of
the restricted perverse object. Thus the simple tests hold and give
`HasLocalColumns B k g t`. The perversity and boundary conditions remain
geometric hypotheses.
