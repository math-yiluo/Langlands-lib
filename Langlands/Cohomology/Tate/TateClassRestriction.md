# Tate classes on subgroups and corestrictions of cup products

Let $G$ be a finite group, $C$ an integral representation (over `IntegralScalar`) and
$u\in H^2(G,C)$ a Tate class: `IsTateClass C u` asks, for every subgroup $S$, that
$H^1(S,C)=0$ and that the restriction of $u$ generates $H^2(S,C)$ with order $|S|$. The module
`Langlands.Cohomology.Tate.TateClassRestriction` proves that this property passes to subgroups
and computes the corestrictions of cup products with $u$.

## Subgroups

`imageSubgroup D S` is the image in $G$ of a subgroup $S$ of a subgroup $D$, `imageEquiv D S`
the isomorphism from $S$ onto it, and `imageCohomologyIso` the induced isomorphism of
cohomology (Mathlib's `groupCohomology.mapIso`), under which restriction from $G$ to the image
is restriction from $G$ to $D$ followed by restriction to $S$
(`imageCohomologyIso_restriction`). Hence `IsTateClass.res`: the restriction of a Tate class to
a subgroup $D$ is a Tate class of $D$, since the three conditions for a subgroup of $D$ are the
conditions for its image in $G$.

## Cup products and corestriction

Let $X$ be a representation whose underlying module is free and put
$\theta=$ `tensorH2Cup C X n u`$\colon\widehat H^n(G,X)\to\widehat H^{2+n}(G,C\otimes X)$, left
cup product with the Tate class `tateClassTwo C u` of degree two corresponding to $u$.
`restriction_tateClassTwo` identifies the restriction of that class with the class of the
restricted cohomology class.

- `corestriction_tensorH2Cup`: $\operatorname{Cor}_D(\operatorname{Res}_D(u)\smile y)
  =u\smile\operatorname{Cor}_D(y)$, by the left projection formula
  (`tensorCup_corestriction_left` in
  `Langlands.ClassFieldTheory.Local.ClassFormationTransferLawsProof`).
- `range_corestriction_tensor`: for a Tate class $u$ and every subgroup $D$,
  $$\operatorname{Cor}_D\,\widehat H^{2+n}(D,C\otimes X)=\theta\bigl(\operatorname{Cor}_D\,
  \widehat H^n(D,X)\bigr).$$
  Tate's theorem for the free coefficient $X$ (`freeTensorCup`), applied to $D$ and the
  restricted Tate class, makes cup product with $\operatorname{Res}_D(u)$ surjective onto
  $\widehat H^{2+n}(D,C\otimes X)$.
- `tensorH2Cup_corestriction_mem_range`: let $\pi\colon I\to C$ be a map of representations and
  suppose that $\operatorname{Res}_D(u)$ is the image of a class $w\in H^2(D,I)$. Then
  $u\smile\operatorname{Cor}_D(y)=(\pi\otimes 1)_*\operatorname{Cor}_D(\tilde w\smile y)$, where
  $\tilde w$ is the Tate class of $w$; the proof uses naturality of the comparison with ordinary
  cohomology, of `tensorCup` and of corestriction.
- `range_tensor_map_eq`: let $(D_i)$ be subgroups such that the image of
  $\widehat H^{2+n}(G,I\otimes X)$ in $\widehat H^{2+n}(G,C\otimes X)$ is contained in the sum
  of the corestrictions from the $D_i$ (`hsupp`), and such that each
  $\operatorname{Res}_{D_i}(u)$ lifts to $I$ (`hlift`). Then that image is exactly
  $$\theta\Bigl(\sum_i\operatorname{Cor}_{D_i}\widehat H^n(D_i,X)\Bigr).$$

## Mathematical origin

This is the cohomological core of Tate's computation of the cohomology of tori over number
fields: with $C$ the idèle classes, $I$ the idèles and $D_i$ the decomposition groups, the
image of the idèles in degree zero corresponds under Tate–Nakayama to the sum of the
corestrictions of the local groups (Kottwitz, *Stable trace formula: cuspidal tempered terms*
(1984), §3.4, pp. 621–622, which reviews this duality). The proofs here are internal
consequences of Tate's theorem (`freeTensorCup`), the projection formula and naturality.
