# Principal congruence subgroups and the big cell of a simple root

Let \(\widetilde G\) be the extension of \(\mathrm{GL}_{m+1}(F)\) by a
central cocycle \(\sigma\) with values in \(\mu_n(F)\), where \(F\) is a
nonarchimedean local field and \((n:F)\neq0\). Let \(\widetilde T\) be the
covered diagonal torus, \(\widetilde N\) the lifted upper unipotent group
(`kpWhittakerSubgroup`), and \(V_M\) the lifted principal congruence subgroup
of level \(M\) (`kpLevelSubgroup` of
`Langlands.Covering.KazhdanPatterson.CoverPrincipalLevel`). For a genuine
principal series datum \(P\) (`KPPrincipalSeriesCharacter`) with inducing
subgroup \(\Omega\subseteq\widetilde T\), this module studies the set
\(\widetilde N\,\Omega\,V_M\). It shows when the big-cell element
\(\bar{\tilde u}(t)\,\tilde u(s)\) of a simple root lies in it.

Functions supported on \(\widetilde N\,\Omega\,V\) and equal there to a given
element of the induced representation are the test vectors that the
composite of the two operators of a simple reflection is evaluated on. That
composite is computed by Kazhdan and Patterson through the rank-one Bruhat
decomposition (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), pp. 68–71).
The statements below are the congruence-level facts that this evaluation
uses.

## Valuations and Hensel's lemma

Write \(v\) for the valuation `ValuativeRel.valuation F`, \(|\cdot|\) for the
residue-normalized absolute value, and \(\varpi\) for a uniformizing element.

- `residueAbs_lt_of_valuation_lt`, `valuation_le_iff_residueAbs_le`: the
  valuation and \(|\cdot|\) induce the same order on \(F\).
- `exists_valuation_eq_pow`: a nonzero \(x\) with \(v(x)\le1\) has
  \(v(x)=v(\varpi)^e\) for some natural \(e\).
- `exists_pow_eq_of_valuation_sub_one_le`: there is \(M_1\) such that for
  every \(M\ge M_1\), every \(x\) with \(v(x-1)\le v(\varpi)^M\) is an
  \(n\)-th power of a unit. Write \(v(n^2\varpi)=v(\varpi)^{M_1-1}\). Then
  \(x=1+n^2\varpi\,t\) with \(t\) integral. The Library's Hensel statement
  `ClassFieldTheory.Global.exists_one_add_mul_mul_pow_eq` over the complete
  valuation ring gives \(x=(1+n\varpi z)^n\).

## Row \(k'\) of a product with an upper triangular matrix

For \(k\neq k'\) and a matrix \(\beta\) with \(\beta_{k'k}=0\), put
\(X=\beta\,(1+tE_{k'k})(1+sE_{kk'})\).

- `mul_transvection_mul_transvection_apply_left`:
  \(X_{k'k}=\beta_{k'k'}\,t\).
- `mul_transvection_mul_transvection_apply_diag`:
  \(X_{k'k'}=\beta_{k'k'}(1+ts)\).

## Transvections at a principal level

- `transvectionUnit_mem_principalLevelSubgroup`: if
  \(v(c)\le v(\varpi)^M\), the transvection \(1+cE_{ij}\) (\(i\neq j\)) lies
  in the principal congruence subgroup of level \(M\). Its entries and those
  of its inverse \(1-cE_{ij}\) are congruent to those of the identity.

## The Borel subgroup of the cover

These statements concern the parabolic of the empty set of simple roots,
which is the Borel subgroup.

- `kpStandardUnipotent_empty`, `kpStandardLevi_empty`: for the empty set of
  simple roots, the standard unipotent radical is \(\widetilde N\) and the
  standard Levi subgroup is \(\widetilde T\).
- `leviPreimage_le_kpBorel`, `isUpperTriangular_of_mem_kpBorel`:
  \(\widetilde T\) lies in the lifted Borel subgroup `kpBorel`, whose
  elements lie over upper triangular matrices.
- `conj_mem_kpWhittakerSubgroup`,
  `eq_one_of_mem_leviPreimage_of_mem_kpWhittakerSubgroup`: \(\widetilde T\)
  normalizes \(\widetilde N\), and \(\widetilde T\cap\widetilde N=1\). Both
  come from the semidirect triple `kpParabolicTriple` of the singleton block
  shape.

## Lower root lifts at a good level

Fix positions \(k\) and \(k'=k+1\).

- `transvectionUnit_mem_oppositeUnipotentSubgroup`: the lower transvection
  \(1+cE_{k'k}\) lies in the opposite radical of the Borel subgroup.
- `kpOppositeBlockSplitting_transvectionUnit`: on these transvections, the
  splitting `kpOppositeBlockSplitting` of the opposite radical agrees with
  the canonical root lift `kpCanonicalRootLift` for the root \((k',k)\). Both are
  homomorphic lifts of the root subgroup, so `kpCanonicalRootLift_eq_of_hom` applies.
- `kpCanonicalRootLift_mem_kpLevelSubgroup`: at a good level \(M\)
  (`IsKPGoodLevel`), the canonical lift of \(1+cE_{k'k}\) with
  \(v(c)\le v(\varpi)^M\) lies in \(V_M\). This uses
  `IsKPGoodLevel.mem_inf_opposite_iff`.

## The set \(\widetilde N\,\Omega\,V\)

- `eq_one_of_mem_oppositeUnipotentSubgroup_of_isUpperTriangular`: an element
  of the opposite radical of the Borel subgroup that is upper triangular is
  the identity.
- `KPPrincipalSeriesCharacter.cellSet hn V`: the set of products
  \(u\,b\,v\) with \(u\in\widetilde N\), \(b\in\Omega\) and \(v\in V\).

Assume that \(\sigma\) restricts on the diagonal torus to the parameter-\(c\)
torus pairing `torusPairing H c` of a bimultiplicative \(H\) (hypothesis
`hσ`), and that \(\mu_n(F)\) is killed by \(n\) (hypothesis `hA`). Let
\(\varpi\) be a uniformizing element. Let \(M\) be a level such that every \(x\) with
\(v(x-1)\le v(\varpi)^M\) is an \(n\)-th power. By
`exists_pow_eq_of_valuation_sub_one_le`, every large enough \(M\) has this
property.

- `KPPrincipalSeriesCharacter.mem_subgroup_of_mem_kpLevelSubgroup`: an
  element of \(\widetilde T\cap V_M\) lies in \(\Omega\). Its diagonal
  entries are congruent to \(1\), hence equal to \(w_i^n\). So it is a
  central element times the power section `kpTorusPowerSection` at \(w\).
  Both factors lie in the maximal abelian subgroup \(\Omega\).
- `KPPrincipalSeriesCharacter.mem_subgroup_of_mem_cellSet`: at a good level
  \(M\) with the property above, an element of \(\widetilde T\) that lies in
  \(\widetilde N\,\Omega\,V_M\) lies in \(\Omega\). The factorization
  `IsKPGoodLevel.factor` writes the \(V_M\)-factor as
  \(\bar{\tilde n}\,t\,\tilde n\), with \(\bar{\tilde n}\) in the lifted
  opposite radical, \(t\in\widetilde T\cap V_M\) and
  \(\tilde n\in\widetilde N\). Then \(\bar{\tilde n}\) lies in the Borel
  subgroup, so it is trivial. The element of \(\widetilde T\) differs from
  the element \(b\,t\in\Omega\) by an element of
  \(\widetilde T\cap\widetilde N=1\).

## The big cell of a simple root

Let \(g\) lie over the permutation matrix of the transposition of \(k\) and
\(k'\). Write \(\tilde u(b)\) for `kpTransvectionLift`,
\(\bar{\tilde u}(b)=g^{-1}\tilde u(b)g\), \(d=1+ts\), and
\(\tilde t(t,s)\) for the middle factor `kpSimpleCompositeTorus` of
`Langlands.Covering.KazhdanPatterson.KPSimpleCompositeBruhat`, which lies in
the covered diagonal torus when \(d\neq0\).

- `KPPrincipalSeriesCharacter.mem_cellSet_iff`: at a good level \(M\) with
  the \(n\)-th power property,
  \(\bar{\tilde u}(t)\,\tilde u(s)\in\widetilde N\,\Omega\,V_M\) if and only
  if \(d\neq0\), \(v(t/d)\le v(\varpi)^M\) and \(\tilde t(t,s)\in\Omega\).

  For the forward direction, write
  \(\bar{\tilde u}(t)\,\tilde u(s)=u\,b\,v\) and let \(\beta\) be the
  upper triangular image of \((ub)^{-1}\). The image of \(v\) is
  \(\beta\,(1+tE_{k'k})(1+sE_{kk'})\). Its \((k',k')\) entry
  \(\beta_{k'k'}d\) is congruent to \(1\), so it is a unit and \(d\neq0\).
  Its \((k',k)\) entry \(\beta_{k'k'}t\) has valuation at most
  \(v(\varpi)^M\), which gives \(v(t/d)\le v(\varpi)^M\). The Bruhat
  decomposition
  \(\bar{\tilde u}(t)\,\tilde u(s)=\tilde u(s/d)\,\tilde t(t,s)\,
  \bar{\tilde u}(t/d)\) (`kpSimpleComposite_bruhat`) and
  `kpCanonicalRootLift_mem_kpLevelSubgroup` then place \(\tilde t(t,s)\) in
  \(\widetilde N\,\Omega\,V_M\). So it lies in \(\Omega\) by
  `mem_subgroup_of_mem_cellSet`. The converse reads the same decomposition
  as a product \(u\,b\,v\).
