# Transport of realizations along equivalences of global endoscopic data

This module proves `Langlands.Endoscopy.Global.Setting.RealizationTransportStatement`
(stated in `Langlands.Endoscopy.Global.EllipticData`) as the theorem
`Langlands.Endoscopy.Global.Setting.realizationTransport`: for a setting
`S : Setting F`, data `D E : S.Datum` with `D.Equivalent E` and a realization
`R : Realization D`, there is a realization `R'` of `E` with `R'.group = R.group`, and
`R'` is relevant at every place if `R` is.

The mathematics is that of Arthur, *A stable trace formula I* (J. Inst. Math. Jussieu 1,
2002), §4, pp. 57–58: relevance of a global datum is a property of its equivalence class.
An equivalence from `D` to `E` (Kottwitz–Shelstad, *Foundations of twisted endoscopy*,
(2.1.5)–(2.1.6); `GlobalEndoscopicDatum.IsEquivalence`) is an element $x\in\widehat G$ with
$(x,1)\,\mathcal G'_D\,(x,1)^{-1}=\mathcal G'_E$ and $xs_Dx^{-1}\in Z(\widehat G)s_E$.
The realization of `E` keeps the group $G'$ and replaces the Galois form ${}^LG'$ of `R`
by its conjugate under $(x,1)$ and every dual torus embedding of the dual models by its
composite with conjugation by $x$. Only the first two conditions of the equivalence are
used.

## Conjugate matrix L-groups

In the namespace `Langlands.Endoscopy.Generic.MatrixLGroup`:

* `conjGroup x H` is the conjugate $(x,1)H(x,1)^{-1}$ of a subgroup $H$ of
  $\mathrm{GL}_n(\mathbb C)\times W$, written with `ConjAct` as in
  `GlobalEndoscopicDatum.IsEquivalence`. `mem_conjGroup_iff`: $(g,w)$ lies in it if and
  only if $(x^{-1}gx,w)\in H$; `conj_mem_conjGroup` is the direct image form.
  `conjGroup_comap` proves that conjugation commutes with the pullback along a
  homomorphism of Weil-type groups (`overWeilMap`), and `preimage_conjGroup` that the
  matrices over $1$ of the conjugate are the image of those of $H$ under
  $g\mapsto xgx^{-1}$.
* `L.conj x` is the matrix L-group with the same `n` and the group `conjGroup x L.group`.
  Its connectedness condition holds because a continuous image of a connected set is
  connected. `mem_dual_conj_iff`: its dual group is $x\widehat G x^{-1}$.
* `algebraic_conj`: if the dual group of `L` is Zariski closed (`MatrixLGroup.Algebraic`),
  so is that of `L.conj x`. A polynomial $p$ in the matrix entries gives, by the linear
  substitution $z\mapsto x^{-1}zx$ (`MvPolynomial.bind₁` with linear forms in the entries,
  evaluated by `MvPolynomial.eval₂Hom_bind₁`), a polynomial $q$ with
  $q(z)=p(x^{-1}zx)$; if $p$ vanishes on $\widehat G$ then $q$ vanishes on
  $x\widehat Gx^{-1}$, hence at $y$, so $p$ vanishes at $x^{-1}yx$.
* `reductive_conj`: the condition that the dual group has no nontrivial normal subgroup
  of unipotent matrices passes to the conjugate. For such a subgroup $N$ of
  $x\widehat Gx^{-1}$, its inverse image under the conjugation map
  $\varphi:\widehat G\to x\widehat Gx^{-1}$ is normal and unipotent, since
  $g-1=x^{-1}\bigl((xgx^{-1})-1\bigr)x$ and `Units.conj_pow'`; so it is trivial, and since
  $\varphi$ is surjective, $N$ is trivial.

## Conjugate dual models

In the namespace `Langlands.Stabilization.Elliptic`:

* `polynomial_entries_mul`: if the entries of $M(r)$ are polynomial in $r\in\mathbb C$,
  so are those of $AM(r)B$.
* `IsDualRoot.conj` and `IsDualRoot.of_conj`: a lattice element is a dual root for the
  embedding $j$ into `L` if and only if it is one for $\operatorname{Ad}(x)\circ j$ into
  `L.conj x`; the root homomorphism $u$ is replaced by $xux^{-1}$, respectively
  $x^{-1}ux$.
* `IsDualEmbedding.conj`: $\operatorname{Ad}(x)\circ j$ is a dual embedding into
  `L.conj x` if $j$ is one into `L`: injectivity and the inclusion in the dual group are
  clear; the matrix $p$ diagonalizing $j$ is replaced by $px^{-1}$; the centralizer of the
  image in the dual group is conjugated by $x$; the same root datum `P` serves, since by
  the previous item the dual roots are unchanged; and a lift $(g,\sigma)$ realizing the
  Galois action is replaced by $(xgx^{-1},\sigma)$.
* `DualModel.conj dm x hH c` turns a dual model `dm` for `L` into one for the matrix
  L-group `⟨L.n, H, c⟩`, for any subgroup `H` with `hH : H = conjGroup x L.group`. Stating
  it for such an `H` lets the same construction serve both for `L.conj x` and for the
  pullback of a conjugate along a local map, which by `conjGroup_comap` is the conjugate
  of the pullback. The group is closed as the inverse image of the closed group of `L` under the
  continuous map $(g,\sigma)\mapsto(x^{-1}gx,\sigma)$; a continuous section $s$ is replaced by $xsx^{-1}$; the two conditions
  on the dual group come from `algebraic_conj` and `reductive_conj`; the embeddings are
  `(MulAut.conj x).toMonoidHom.comp (dm.embed b)` (`DualModel.conj_embed`), dual by
  `IsDualEmbedding.conj`; and in the comparison of embeddings a conjugating element $y$
  of $\widehat G$ corresponds to $xyx^{-1}$ of $x\widehat Gx^{-1}$.

## The transported realization

In the namespace `Langlands.Endoscopy.Global.Realization`, fix an equivalence
`h : D.IsEquivalence E x`.

* `conjGroup_eq_of_isEquivalence`, `mem_group_iff_of_isEquivalence` and
  `mem_dual_iff_of_isEquivalence`: $\mathcal G'_E$ is `conjGroup x` of $\mathcal G'_D$,
  so $y\in\mathcal G'_E$ if and only if $(x^{-1}y_1x,y_2)\in\mathcal G'_D$, and
  $g\in\widehat G'_E$ if and only if $x^{-1}gx\in\widehat G'_D$.
* `transport h R` is the realization of `E` with the same group and quasi-split
  structure, the Galois form `conjGroup x R.galoisGroup`, the dual model
  `R.dualModel.conj x rfl _` and the local dual models
  `(R.localDualModel v).conj x (conjGroup_comap x R.galoisGroup _) _`. Its dual group is
  $x\widehat G'_Dx^{-1}=\widehat G'_E$. For the outer-action condition, an element $y$ of
  $\mathcal G'_E$ gives $y'=(x^{-1}y_1x,y_2)\in\mathcal G'_D$; the condition for `R`
  gives $g$ with $(g,\sigma)$ in the Galois form of `R` over the projection $\sigma$ of
  $y_2$ and $k\in\widehat G'_D$ with $\operatorname{Ad}(y'_1)=\operatorname{Ad}(gk)$ on
  $\widehat G'_D$; then $(xgx^{-1},\sigma)$ lies in the conjugated Galois form,
  $xkx^{-1}\in\widehat G'_E$, and $\operatorname{Ad}(y_1)=\operatorname{Ad}(xgx^{-1}\cdot
  xkx^{-1})$ on $\widehat G'_E$. `transport_group` records that the group is unchanged.
* `IsRelevantAt.transport`: relevance at a place $v$ is preserved. An admissible
  isomorphism of tori for `R` (`Realization.AdmissibleTorus`), with conjugating element
  $w\in\widehat G$, has the same source, target and isomorphism as one for `transport h R`,
  with conjugating element $wx^{-1}$, which lies in $\widehat G$ because $x$ does: the
  local dual embedding of the transported realization is $x\,j\,x^{-1}$. The image point
  in $G^*_v(F_v)$ depends only on the isomorphism and the target, so strong regularity and
  stable conjugacy are unchanged. `IsRelevant.transport` applies this at every place.

`Setting.realizationTransport` assembles these: given an equivalence $x$ from `D` to `E`
and `R`, the realization `transport h R` has the group of `R` and is relevant if `R` is.
