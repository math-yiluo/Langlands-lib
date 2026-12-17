# Finite orbit maps from proper group schemes

`Langlands.GroupScheme.finiteOrbitMap` proves `FiniteOrbitMapStatement`.
Let a proper group scheme $G$ over $S$ act on a separated $S$-scheme $X$.
Write $r\colon G\to X$ for the orbit map of a section $x$ and $D\to S$
for the pullback of the stabilizer scheme along $x$. If $D\to S$ is finite,
then $r$ is finite and $r^*L$ is ample for every ample line bundle $L$ on $X$.

## The self fibre product

`SchemeAction.orbitMap_relation` proves the pullback property of the maps
that give the isomorphism
$$
G\times_S D \longrightarrow G\times_X G,\qquad (g,h)\longmapsto (gh,g).
$$
Indeed, for any test scheme $T$ over $S$, the point $h$ fixes $x_T$, so
$r(gh)=r(g)$. Conversely, if $r(a)=r(g)$ then $g^{-1}a$ fixes $x_T$.
The universal property of the stabilizer gives a unique $T$-point of $D$
with this image in $G$. This proves existence and uniqueness for every
pullback cone, including those with nonreduced test schemes.

Forgetting the structure maps to $S$ preserves the pullback squares defining
$D$ and the self fibre product. The second projection from $G\times_X G$
corresponds to the first projection from $G\times_S D$. This is a base
change of $D\to S$, hence finite (`SchemeAction.finite_second_projection`).

## From finite fibres to ampleness

`finite_of_self_pullback` applies to any proper morphism $f\colon Y\to Z$
whose second projection $p_2\colon Y\times_Z Y\to Y$ is finite. For a
nonempty fibre over $z$, choose $y$ in the fibre. For each $y'$ over $z$,
`Scheme.Pullback.exists_preimage_pullback` gives a point of $Y\times_Z Y$
with projections $y'$ and $y$. Thus the finite set $p_2^{-1}(y)$ maps onto
$f^{-1}(z)$ under the first projection. Empty fibres are finite as well.
As $f$ is locally of finite type, these finite fibres imply local
quasi-finiteness. The proper case of Zariski's main theorem gives finiteness.

The composite of $r$ with $X\to S$ is proper, and $X\to S$ is separated,
so `IsProper.of_comp` gives properness of $r$. Applying the preceding
argument proves that $r$ is finite, hence affine. The Library theorem
`LineBundle.IsAmple.pullback_of_isAffineHom` now gives absolute ampleness
of $r^*L$.

This is an auxiliary geometric argument for the setting of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 7.5.1,
pp. 122–123 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
There an abelian variety acts on a projective scheme with finite stabilizers.
The result above applies to its orbit maps and the hyperplane line bundle.
The cohomological freeness assertion of the proposition is outside its scope.
