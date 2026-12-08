# The adelic unipotent lift as a family of local lifts

On the number field cover of \(\mathrm{GL}_r(\mathbb A_K)\), the canonical lift of an adelic upper
unitriangular matrix \(u\) is the image under `D.coverMap` of the family of the canonical local
lifts of the local matrices \(u_v\). This module proves that identity, computes the restrictions of
that family to a set \(S\) of places and to its complement (they are the families of the matrices
whose entries are multiplied by the idempotent adeles \(1_S\) and \(1 - 1_S\)), and, for a finite
set \(S\) of places such that every place outside \(S\) is tame, decides when the lift lies in the
subgroup \(\widetilde G_{\mathbb A}(S)\). These are the steps that let the unipotent
variable of the Whittaker integral be split into its components at the places of \(S\) and outside
\(S\), as in Kazhdan and Patterson, *Metaplectic forms* (Publ. Math. IHES 59, 1984), §II.2,
pp. 119–120. The statements are internal steps; none is a literature statement formalized verbatim.

Notation: `KTheory.NumberFieldPlace K` is the set of places of \(K\); `kpAdeleEval v` is the
component at \(v\) of an adele and `kpAdelicGLEval r v` the local matrix at \(v\) of an adelic
matrix; `kpNumberFieldIntegralRings v` is the ring of integers \(\mathcal O_v\) at a finite place
(and the whole completion at an archimedean place); `kpNumberFieldTamePlaces n` is the set of tame
places (finite places with \(|n|_v = 1\)). `D` is a restricted product cover of
\(\mathrm{GL}_r(\mathbb A_K)\) over the tame levels (`RestrictedProductCocycleData`), with
coefficients `A` killed by `n` (`hA`); `D.RestrictedLocalCovers` is the restricted product of the
local covers with respect to the lifted levels `D.liftedLevel v`, `D.coverMap` its map to the
adelic cover, `D.restrictIn S x` the family equal to `x` at the places of `S` and to `1` elsewhere,
and `kpNumberFieldAdelicProjection D` the projection to \(\mathrm{GL}_r(\mathbb A_K)\).
`kpLocalUpperUnipotentLift D hA v` is the canonical local lift of the upper unitriangular group
at \(v\), and `borelMatrixUpperUnipotent X` the upper unitriangular matrix whose entries above the
diagonal are those of `X`. `kpPlaceSetIdempotent S` is the adele \(1_S\) and `kpPlaceSetCover D S`
is \(\widetilde G_{\mathbb A}(S)\), the image of the families whose components outside `S` lie in
the lifted levels.

## Definitions

- `kpUpperUnipotentEval v`: the homomorphism from the adelic upper unitriangular group to the
  local upper unitriangular group at \(v\), \(u \mapsto u_v\).
- `kpUnipotentLocalFamily D hA u`: the family \(v \mapsto\) `kpLocalUpperUnipotentLift D hA v`
  \((u_v)\), an element of `D.RestrictedLocalCovers`. At almost every place the place is tame and
  \(u_v\) is integral (the entries of an adele are integral at almost every place), and there the
  canonical local lift lies in the lifted level (`kpLocalUpperUnipotentLift_mem_liftedLevel`).
- `kpUnipotentLocalFamilyHom D hA`: the same map as a group homomorphism.

## Results

- `upperUnipotent_val_mem_integralSubgroup_iff`: an upper unitriangular matrix over a field lies in
  the integral subgroup \(\mathrm{GL}_r(R)\) of a subring \(R\) exactly when its entries above the
  diagonal lie in \(R\) (its determinant is \(1\), so its inverse is integral by the adjugate
  formula).
- `kpUpperUnipotentEval_val`, `kpUpperUnipotentEval_apply`,
  `kpUpperUnipotentEval_borelMatrixUpperUnipotent_apply`: the local matrix of \(u\) is
  `kpAdelicGLEval r v` of \(u\), and the entry \((i, j)\), \(i < j\), of the local matrix of
  `borelMatrixUpperUnipotent X` is the component at \(v\) of `X i j`.
- `kpUpperUnipotentEval_borelMatrixUpperUnipotent_smul_of_eval_eq_one`,
  `..._of_eval_eq_zero`: at a place where an adele \(E\) has component \(1\), multiplying `X` by
  \(E\) does not change the local matrix; where \(E\) has component \(0\), the local matrix becomes
  \(1\).
- `weylInversionMatrix_smul`: multiplying the coordinates of `weylInversionMatrix w` by a scalar
  multiplies the matrix by it.
- `kpUnipotentLocalFamily_apply`, `projection_coverMap_kpUnipotentLocalFamily`: the component at
  \(v\) of the family, and the projection of `D.coverMap (kpUnipotentLocalFamily D hA u)` is
  \(u\) (checked at every place by `kpAdelicGLEval_projection_coverMap`).
- `borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily`: for the canonical unipotent lift family
  `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ` of the number field cover,
  `borelUnipotentLift … X = D.coverMap (kpUnipotentLocalFamily D hA (borelMatrixUpperUnipotent X))`.
  Proof: the left side is the homomorphic splitting of the adelic upper unitriangular group given
  by `borelUnipotentSplitting` (`borelUnipotentLift_eq_compatible`,
  `isCompatibleBorelLift_splitting`); the right side is another homomorphic section of the
  projection (`kpUnipotentLocalFamilyHom` composed with `D.coverMap`). The kernel of the
  projection is central and killed by \(n\), and the \(n\)-th power map of the adelic upper
  unitriangular group is surjective because \(n\) is a unit in \(\mathbb A_K\)
  (`upperUnipotentUnitPowerHomeomorph`), so two such sections agree (`hom_eq_of_pow_surjective`).
- `restrictIn_kpUnipotentLocalFamily`: `D.restrictIn S` of the family of
  `borelMatrixUpperUnipotent X` is the family of `borelMatrixUpperUnipotent (1_S • X)`;
  `restrictIn_compl_kpUnipotentLocalFamily`: `D.restrictIn Sᶜ` of it is the family of
  `borelMatrixUpperUnipotent ((1 - 1_S) • X)`. Both are checked at every place with the two
  `smul` lemmas above.
- `kpUnipotentLocalFamily_mem_liftedLevel`: at a tame place where the entries of \(u_v\) above the
  diagonal are integral, the component of the family lies in the lifted level.
- `kpAdelicGLEval_projection_mem_of_mem_kpPlaceSetCover`: for \(g \in \widetilde G_{\mathbb A}(S)\)
  and \(v \notin S\), the local matrix at \(v\) of the projection of \(g\) lies in the tame level at
  \(v\).
- `coverMap_kpUnipotentLocalFamily_mem_kpPlaceSetCover_iff`: if every place outside `S` is tame,
  `D.coverMap (kpUnipotentLocalFamily D hA u)` lies in \(\widetilde G_{\mathbb A}(S)\) exactly when
  every entry of \(u\) above the diagonal has integral component at every place outside `S`. The
  forward direction uses the previous lemma and the projection identity; the backward direction
  exhibits the family itself.
