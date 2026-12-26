# Auxiliary data in the induction on derived dimension

`Langlands.Endoscopy.Global.AuxiliaryInduction` connects the auxiliary data of
`Langlands.Endoscopy.Global.QuasiSplitAuxiliary` (auxiliary data with `G̃'` quasi-split) with the induction order of
`Langlands.Stabilization.Geometric.ProperTransfers`. There
`Component.derivedDimension` is the dimension of the Lie algebra of the derived group of a
component. `GlobalKGroup.Smaller H G` says that every component of `H` has smaller derived
dimension than every component of `G`, or equal derived dimension with `H` quasi-split and
`G` not quasi-split.

## Mathematical background

Arthur's stabilization (*A stable trace formula I*) runs by induction on $\dim G_{\rm der}$. Let
$(G',\mathcal G',s',\xi')$ be an endoscopic datum of $G$. Then $\widehat G'$ is the identity
component of the centralizer of the semisimple element $s'$ in $\widehat G$, so it contains a
maximal torus of $\widehat G$ and its roots are among those of $\widehat G$. The derived
dimension of $G'$ is the number of roots plus the semisimple rank, so it is at most that of
$G$, with equality exactly when $\widehat G'=\widehat G$. In that case $\mathcal G'={}^LG$ and
the quasi-split group $G'$ has the based root datum and Galois action of the quasi-split
inner form $G^*$, hence is isomorphic to it. For auxiliary data, $\widetilde G'\to G'$ is
surjective with central torus kernel $\widetilde C'$, and $\widetilde C'\cap\widetilde G'_{\rm der}$ is finite. So the
derived groups are isogenous and have the same dimension.

## Statements

The file states these two facts and does not prove them.

* `Realization.DerivedDimensionStatement`: for every `S : Setting F`, datum `D : S.Datum`,
  realization `R : Realization D` and component index `j` of `S.G`, the derived dimension of
  `R.group` is at most that of `S.G.component j`. If they are equal, then `S.twist.star.G` and
  `R.group.G` are isomorphic.
* `Realization.QuasiSplitAuxiliary.DerivedDimensionStatement`: for every auxiliary datum `A` of a
  realization `R`, each component of `A.H` has the derived dimension of `R.group`.

## Results

For `A : R.QuasiSplitAuxiliary`:

* `base_isQuasiSplit`: `A.base.toMultipleGroup.IsQuasiSplit`, from `quasiSplit_base`.
* `isQuasiSplit`: `A.H.toMultipleGroup.IsQuasiSplit`, from the field `quasiSplit`.
* `innerAtEquality hR hA i j h`: assume the two statements. If component `i` of `A.H` and
  component `j` of `S.G` have the same derived dimension, then for `t = S.twist` and some
  component `k` of the base, `t.star.G` is isomorphic to `(A.base.component k).G`. The proof
  composes the isomorphism `S.twist.star.G ≅ R.group.G` from the equality case with the
  inverse of `A.baseIso` at `k = A.baseIndex`.
* `smaller hR hA hproper`: assume the two statements, and assume (`hproper`) that if `S.G` is
  quasi-split then `S.twist.star.G` is not isomorphic to `R.group.G`. Then
  `A.H.Smaller S.G`. The strict case is immediate. In the case of equality `A.H` is
  quasi-split by `isQuasiSplit`, and `S.G` is not quasi-split, since otherwise the equality
  case would give an isomorphism that `hproper` excludes.

`hproper` fails only when `G` is quasi-split and `G'` is isomorphic to `G`. By the dimension
count above, the datum is then that of `G` itself, which is not among the proper terms. The
file does not state this last step.
