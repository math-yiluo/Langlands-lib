# Descent of conjugation

Let $i:H\hookrightarrow G$ and $j:K\hookrightarrow G$ be closed subgroups
of a group scheme over $S$, with $H$ commutative. Suppose $U\to S$ is
flat, surjective and quasi-compact. Let $g\in G(U)$ conjugate $H_U$ to
$K_U$, in the sense of `SubgroupFunctor.IsConjugatingPoint` on all
further tests. Assume that for every pair $a,b:V\to U$ over $S$,

$$
  (a^*g)^{-1} b^*g \in i(H(V)).
$$

`Langlands.GroupScheme.FpqcConjugationStatement` asserts that there is
a unique isomorphism $e:H\to K$ over $S$ with
$(j\circ e)_U=\operatorname{Int}(g)\circ i_U$. The right hand side is
the family `HomScheme.conjugationFamily i g`.

This generalizes the descent argument for the regular centralizer in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.1, pp. 29–30.
If $g$ carries a given section of a group action to another, any two
pullbacks of $g$ differ as above by an element fixing the first section.
For commutative stabilizers that difference acts trivially by conjugation
on the source. Descent of the induced isomorphism therefore requires no
global choice of $g$.
