# Gluing middle cuts by two adjunctions

`Langlands.Geometry.Perverse.openClosedCut` proves
[`OpenClosedCutStatement`](OpenClosedCut.md). Fix a complex $K$ on $X$ and a
cut index $n$. Let $j:U\to X$ be the open immersion and $i:Z\to X$ the
complementary closed immersion. The field and finiteness hypotheses make $X$
noetherian, so $U$ is noetherian and $j$ is quasi-compact. Thus
[`pushStable_of_separated`](SeparatedDirectImageProof.md) supplies bounded
constructible direct images for both immersions.

## Lifting a cut along one immersion

For either immersion $f$, suppose given a distinguished triangle
$$
 A' \to f^*K \xrightarrow{q} B' \to A'[1]
$$
with $A'$ of upper bound $n$ and $B'$ of lower bound $n+1$.
`removeByAdjunction` takes a fibre triangle
$$
 C\to K\xrightarrow{v} Rf_*B'\to C[1]
$$
for the adjoint $v$ of $q$. The bounded constructible subcategory is
triangulated, so $C$ belongs to it. Pullback gives a distinguished triangle,
and the counit $\varepsilon:f^*Rf_*B'\to B'$ is invertible by
`isIso_pullPush_counit`. The adjunction identity $\varepsilon\circ f^*v=q$
gives a commutative square with the identity on $f^*K$. `compareFibres`
completes this square to a morphism of triangles. Its other two components
are isomorphisms, so its first component $f^*C\to A'$ is an isomorphism too.
The upper bound passes to $f^*C$ by [invariance under isomorphism](TStructureProof.md).

## Successive fibres and the composite

First apply this construction to the cut on $j^*K$. Then apply it to a cut
on $i^*C$, available because the closed hypothesis gives cuts for **all**
objects of `Db ℓ Z`. The two triangles are
$$
 C\to K\to Rj_*B_U\to C[1],\qquad A\to C\to Ri_*B_Z\to A[1].
$$
We have the upper bound $n$ on $j^*C$ and $i^*A$. By disjointness,
$j^*Ri_*B_Z$ vanishes, so the pullback of the second triangle makes
$j^*A\to j^*C$ invertible. Now both restrictions of $A$ satisfy the upper
bound. Since the images cover $X$, [`le_iff_of_cover`](ImmersionSupportProof.md)
gives the same bound on $A$.

`composeCuts` takes a cone $B$ of the composite $A\to C\to K$. This cone
is bounded constructible, and the octahedral axiom gives a distinguished
triangle
$$
 Ri_*B_Z\to B\to Rj_*B_U\to (Ri_*B_Z)[1].
$$
Both direct images have lower bound $n+1$ by `ge_push`. To see why this
bound passes to $B$, let $L$ have upper bound $n$. Every map $L\to B$
vanishes after composition with $B\to Rj_*B_U$, so exactness of
$\operatorname{Hom}(L,-)$ gives a factorization through $Ri_*B_Z$. That
factor vanishes as well. This is `ge_extension`, and it supplies the second
bound for the required triangle $A\to K\to B\to A[1]$.
