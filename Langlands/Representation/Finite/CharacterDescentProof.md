# Proof of character descent

`Langlands.FiniteCharacter.characterDescent` proves
`Langlands.FiniteCharacter.CharacterDescentStatement`.

Write $j:V\to W$ for the equivariant injection associated to a surjection
$q:H\to G$. Assume its image is exactly $W^{\ker q}$. The field is arbitrary
and the groups and spaces need no finiteness hypotheses.
The lemma `IsInvariantPullback.mem_range_iff` rewrites
membership in its range as being fixed by every $h$ with $q(h)=1$.
If $w\in W_{\chi\circ q}$, each such $h$ acts on $w$ by $\chi(1)=1$.
Thus $w=j(v)$ for a unique $v$. To test $v$ against $g\in G$, choose
$h$ over $g$ and compute

$$
 j(\rho(g)v)=\tau(h)w=\chi(g)w=j(\chi(g)v).
$$

Injectivity gives $v\in V_\chi$. This proves `bijective_pull` and defines
`IsInvariantPullback.equiv`. The underlying linear map determines the
equivalence by extensionality. `pull_symm_apply` identifies the inverse
on a vector by the equation $j(v)=w$.

Let $F$ and $E$ normalize the actions via automorphisms $\sigma$ of $G$
and $\delta$ of $H$. Since $q\delta=\sigma q$ and $\chi\sigma=\chi$,
the character $\chi\circ q$ is $\delta$-invariant. Both restrictions
are therefore defined. The equation $jF=Ej$ on the ambient spaces gives `equiv_restrict` by
equality of the underlying vectors. `symm_restrict` transfers this
equation to the inverse by applying the equivalence.

For $L\xrightarrow{r}H\xrightarrow{q}G$ and $V\xrightarrow{j}W
\xrightarrow{k}U$, equivariance shows that every vector in the image
of $kj$ is fixed by $\ker(qr)$. Conversely, a vector fixed by $\ker(qr)$
is fixed by $\ker r$, hence has the form $k(w)$. Every $h\in\ker q$
lifts to an element of $\ker(qr)$. Intertwining and injectivity of $k$
give $\tau(h)w=w$, so $w$ comes from $V$. This proves `comp`.
The restricted maps compose on underlying vectors, yielding `equiv_comp`
and, by inversion, `symm_comp`.

Finally `compare_common_refinements` compares two pairs of equivalences
$a:V\to X$, $b:W\to X$ and $c:V\to Y$, $d:W\to Y$. If further
equivalences $l:X\to Z$ and $r:Y\to Z$ satisfy $la=rc$ and $lb=rd$,
then $b^{-1}a=d^{-1}c$ by applying the injection $lb$ to both sides.
For character spaces one takes $a,b,c,d,l,r$ to be pullback equivalences.
By `equiv_comp` the two equalities hold when the two routes from each
starting space give the same pullback to the further common refinement.
This is the compatibility required for independence of the comparison.
