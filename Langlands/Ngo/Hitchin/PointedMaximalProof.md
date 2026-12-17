# The greatest pointed stratum has the maximal pair

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 5.4.8
(printed p. 97). The module `PointedMaximalProof` proves the statement
`PointedMaximalStatement` of [PointedMaximal](PointedMaximal.md).
`pointedMaximal_of` derives it from two results stated elsewhere in the
Library: `ToralWallSectionStatement` of [ToralWall](ToralWall.md) and
`PointedIrreducibleStatement` of [PointedIrreducible](PointedIrreducible.md).
The theorem `Langlands.Ngo.Hitchin.pointedMaximal` applies it to their proofs
`toralWallSection` of [ToralWallProof](ToralWallProof.md) and
`pointedIrreducible` of [PointedIrreducibleProof](PointedIrreducibleProof.md).
The Lean proof follows Ngô's argument, but it applies the maximal
monodromy theorem to the split curve itself and not to a normalization
of it.

## Auxiliary lemmas

- `relDim_unique`: a nonempty scheme smooth over a field has only one
  relative dimension. Pick a point and an affine open around it that is
  standard smooth of some dimension $d$ over the field
  (`smooth_field_affine_neighborhood`). Both given dimensions equal $d$ by
  `standardSmooth_dimension_eq_of_etale_source`.
- `smooth_relDim_one`: let $Y$ be connected, and let $q : Y \to X$ be a
  map to a smooth curve over $k$ such that $Y$ is smooth over $k$. If $q$
  is étale on some nonempty open of $Y$, then $Y$ has relative dimension
  one over $k$. By `smoothConnectedRelativeDimension`, $Y$ has some
  relative dimension $n$. On the open, $Y$ has relative dimension $n$
  and also $0 + 1$, since an étale map has relative dimension zero. So
  `relDim_unique` gives $n = 1$.
- `normalization_id`: the identity of a normal scheme is a curve
  normalization in the sense of `IsCurveNormalization`, with the whole
  scheme as the dense open.
- `mark_regular`: let $z$ be a rational point of the pointed space
  `pointedSpace X rs a π x`. For the parameter $b$ obtained by pulling
  back the tautological `pointedParameter` along $z$, the constant mark
  `mark X x` lands in `regularOpen X rs b`. Like the corresponding step of
  `pointedSmoothLocus`, this rewrites $b$ through `mark_map` and uses that
  the pointed base lies over `regularAt`.

## The fibrewise statement

Fix a rational point $z$ of the pointed space $U$ such that the
characteristic of $b$ (with $b$ as above) lies in $V$. The hypothesis on
$V$ makes the cameral curve of $b$ smooth over $k$ and its split curve
$Y$ = `splitCameralCover X P π b` connected.

1. The first projection of $Y$ to the cameral curve is étale
   (`splitCameralFst_etale`). So $Y$ is smooth over $k$, and normal by
   `isNormal_of_smooth`. Hence the identity of $Y$ is a curve
   normalization.
2. Apply the field `geometric` of `IsPointedMonodromy` at $z$ with this
   identity normalization. It gives a unique marked point $m$ and an action
   $\sigma$ of $W \rtimes \Gamma$ on $Y$ that agrees with the split action
   `splitCameralAction`. The inertia and stabilizer of $\sigma$ at $m$ form
   the label of $z$.
3. Regard $Y$ as a curve $C'$ over $k$ with a map $g : C' \to X$ through
   the curve family, which over a rational point is isomorphic to $X$.
   The map $Y \to$ family is surjective (`split_surjective`) and finite
   (`splitCameral_finite`), so $C'$ is proper over $k$ and $g$ is
   surjective. $C'$ is geometrically connected by `algClosedConnected`.
   It has relative dimension one by `smooth_relDim_one`. For the étale
   open we take the preimage of `regularOpen X rs b`, on which the split
   cover is étale over the family (`split_etale`). This open is nonempty
   because the cover is surjective and `mark_regular` gives a point of
   `regularOpen X rs b`.
4. Apply `maximalMonodromy` to $g$, with the Weyl kernel
   $H = \ker(W \rtimes \Gamma \to \Gamma)$ and with $R$ the set of embedded
   reflections $(s_i, 1)$. Here `closure_reflections` of
   [PointedMaximalWallProof](PointedMaximalWallProof.md) gives
   $\langle R \rangle = H$. For each root $i$, `wall_fixed` provides a
   wall section whose zeros are fixed by the split action of $(s_i, 1)$;
   since $\sigma$ agrees with the split action, they are fixed by
   $\sigma$ too. The inertia at $m$ lies in $H$ by the field `weyl`. The
   theorem then identifies the pair (inertia, stabilizer) at $m$ with
   $(H, \top)$, which is the label of $z$.

## The greatest stratum

`PointedIrreducibleStatement` makes the pointed space geometrically
irreducible over $k$, so it is irreducible. By
`FrontierStratification.exists_generic`, there is a greatest index $i$
whose stratum is open and dense. `pointedSmoothLocus`, applied to this
stratum, yields a rational point $z_0$ in it whose characteristic lies
in $V$. The fibrewise statement at $z_0$ gives $L(i) = (H, \top)$.
