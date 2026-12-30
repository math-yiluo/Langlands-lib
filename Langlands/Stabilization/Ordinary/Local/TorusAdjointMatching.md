# Matching two forms together with their embedded tori

In Arthur, *A stable trace formula III*, §7, proof of Lemma 7.2,
pp. 100–101, one needs local isomorphisms that also identify maximal
tori. `TorusAdjointMatchingStatement` gives an exact criterion when the
two inner twists are expressed in coordinates identifying these tori
with a common torus. The criterion works over any field $F$ of
characteristic zero with algebraic closure $K$.

Fix an adjoint quotient $q:G\to A$, maximal tori $i:T\to G$ and
$d:D\to A$, and a surjective homomorphism $p:T\to D$ with $dp=qi$.
Take cocycles $z,w$ of $\mathrm{Gal}(K/F)$ with values in $D(K)$ and
write $a=d(z)$, $b=d(w)$. Let $e:H_K\to G_K$ and $l:J_K\to G_K$
realize the twisted actions defined by $a$ and $b$. Let $j:T\to H$
and $k:T\to J$ satisfy $e j_K=i_K=l k_K$.

The classes of $z$ and $w$ are equal if and only if there exist an
$F$-isomorphism $f:H\to J$ and an element $t\in A(K)$ such that
$f j=k$ and, on geometric points,
$$
 l(f(x))=\operatorname{Int}(t)e(x)\qquad(x\in H(K)).
$$
The equality of classes uses `TwistedConjugacy.cohomologySetoid`, so it
means $w_\sigma=u^{-1}z_\sigma\sigma(u)$ for some $u\in D(K)$. The
statement uses the algebraic quotient for all cocycles. It applies in
particular to locally constant representatives, with exactly the same
equivalence relation.

For the forward implication, the comparison by $d(u^{-1})$ descends
and fixes the chosen torus in geometric coordinates. Conversely, an
inner comparison matching the embeddings acts trivially on $i(T(K))$,
so it lifts to the image torus. Equivariance and faithfulness of the
adjoint action recover the cocycle equation. Identifying the fields and
choosing the common coordinates are separate from this criterion.
