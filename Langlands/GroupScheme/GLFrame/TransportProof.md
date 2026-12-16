# Scalar extension of realized frames

`Langlands.GroupScheme.GLFrame.transport` proves `TransportStatement` for
any rank $r$ and any `Realization` $F$. For a homomorphism $f:R\to S$ of
commutative rings and a finite projective $R$-module $P$ of constant stalk
rank $r$, the comparison is a natural isomorphism of left torsors
\[
  f^*F_R(P) \simeq F_S(S\otimes_R P).
\]
Here `pull` uses `groupIso` to identify the pulled back group with
$\mathrm{GL}_{r,S}$. The proof uses the given realization on both bases.

## The comparison on points

For $j:S\to T$, the first projection identifies points of the pullback over
$j$ with points of the original torsor over $j\circ f$. The equivalence
`project` has inverse `rebasePoint` by the two projection formulas for a
pullback. The map `onPoints` takes the projected point to its frame by
`F.point`, postcomposes that frame with the canonical comparison
\[
  T\otimes_R P \longrightarrow T\otimes_S(S\otimes_R P),
  \qquad t\otimes p\longmapsto t\otimes(1\otimes p),
\]
and uses the inverse frame bijection over $S$. Each step is bijective.

For a further test $g:T\to U$, restriction of a frame extends its linear
map along $g$, evaluates it on the standard frame, and undoes the comparison
between direct and iterated extension. By `ModuleCat.extendScalars_assoc`,
the two ways to pass from $U\otimes_R P$ to
$U\otimes_T(T\otimes_S(S\otimes_R P))$ coincide. Cancelling the outer
comparison isomorphisms gives `rebase_restrict`. Together with the
naturality of projection and `F.natural`, this proves `onPoints_natural`.

For the action, `projectGroup` takes a group point through the inverse of
`groupIso` and projects to the original group. The lemmas
`FppfTorsor.changeGroup_smul` and `FppfTorsor.pullbackPointsEquiv_smul`
show that projection intertwines the two actions with this map on group
points. The matrix of the projected element is unchanged. Indeed,
`matrix_entry` compares entries over $T$ with their images in
$\Gamma(\operatorname{Spec}T,\mathcal O)$, where
`GeneralLinear.pointsEquiv_comp_baseChangeIso_hom` gives equality after
cancelling the inverse group isomorphism. The test comparison `testMap`
is the identity on the underlying scheme, so it fixes these sections.
Now inverse precomposition by the matrix commutes with postcomposition by
the scalar extension comparison. Applying `F.equivariant` on the two bases
gives `onPoints_smul`.

## From points to torsors and sections

The torsors are affine by `FppfTorsor.affine` since the general linear group
is affine and the base is affine. The Yoneda argument in `realize_map`
evaluates a natural family of point maps at an affine presentation of its
source. Every affine point factors through that presentation by a map of
affine tests, so naturality gives the prescribed effect on all such points.
Applying this argument in both directions gives inverse scheme maps.
The inverse laws and equivariance on arbitrary test schemes follow by
restriction to an affine open cover (`affine_ext` and `realize_iso`).

For a module isomorphism $P\to Q$, `F.map_point` and `project_map` reduce
naturality to `rebase_map`, the naturality of `ModuleCat.extendScalarsComp`.
Thus `comparison` assembles the torsor isomorphisms into a natural
isomorphism. Its formula on `rebasePoint` follows by cancelling `project`
with its inverse.

Finally, let $i:R\to T$, $g:T\to U$ and $j:S\to U$ satisfy
$g\circ i=j\circ f$. The first projection of `liftPoint` is the chosen
point over $i$ restricted along $g$, viewed over the equal composite
(`project_lift`). The frame bijection respects this change of index by
`point_cast`. By `F.natural` its frame is the original frame restricted
along $g$. Applying `rebase` now gives exactly `liftFrame`.
