# Proof of the compact type expansion

`kTypeTrace` proves `KTypeTraceStatement` of
`Langlands.Stabilization.Local.WeightedReal.KTypeTrace` (see
[KTypeTrace](KTypeTrace.md)). This expansion is the step in Waldspurger,
*La formule des traces locale tordue*, arXiv:1205.1100v2, §§2.7, 5.2 and
5.4, that writes a weighted trace on compact-finite tests as a sum over the
\(K\)-types. The proof combines two results of the Library: the algebraic
isotypic projections of `KFiniteDual`, and the analytic decomposition of
the operator trace `exists_hasSum_blockTrace` of `IsotypicBlockTrace`.

## Notation

\(V\) is a complex Hilbert space with a jointly continuous representation
\(\sigma\) of a compact group \(K\), and \(F\subseteq V\) is a dense
\(K\)-stable subspace with the restricted representation \(\rho\). The index
\(i\) runs over `KFiniteDual.Block ρ`, the isotypic components of
\(F\) over the group algebra. \(p_i=\) `KFiniteDual.proj i` is the
projection of \(F\) onto the \(i\)-th component \(F_i=\operatorname{im}p_i\).
For a bounded \(U\) on \(V\) and a bounded \(\ell_i:V\to F_i\),
\(U_i=\ell_iU|_{F_i}\) is `actionOnType _ ℓᵢ U`. For a linear \(W:F\to F\),
\(W_i=p_iW|_{F_i}\) is `weightOnType pᵢ W`.

## The abstract expansion

The private theorem `expansion` proves `HasKTypeTraceExpansion F ρ` under
these hypotheses: \(\mu\) is a left invariant probability measure on \(K\),
\(F\) is dense, every vector of \(F\) is finite (its orbit spans a
finite-dimensional space), and \(\rho\) is admissible in the algebraic sense
`IsAdmissibleGKModule`.

**Semisimplicity.** The orbit maps \(k\mapsto\rho(k)x\) are continuous,
because \(\sigma\) is jointly continuous and \(F\) carries the subspace
topology. The private lemma `continuous_coeff` deduces that every algebraic
matrix coefficient \(k\mapsto\varphi(\rho(k)x)\), for an arbitrary linear
form \(\varphi\) on \(F\), is continuous: the orbit lies in the
finite-dimensional span of \(\rho(K)x\), on which \(\varphi\) is
continuous. With all vectors finite, `KFiniteDual.isSemisimpleModule` then
makes \(F\) a semisimple module over the group algebra, so that the
isotypic projections \(p_i\) are defined.

**Role of admissibility.** `isBlockFamily_proj` shows that the \(p_i\)
form a block family (`IsBlockFamily`): they are idempotent, mutually
orthogonal, commute with \(\rho\), preserve every \(K\)-stable subspace,
and every \(x\in F\) is the finite sum \(\sum_ip_ix\). The one property
that uses admissibility is that every \(F_i\) is finite dimensional. This
finiteness is what gives the traces \(\operatorname{tr}_{F_i}\) and
`weightedBlock` on each block a meaning, and it is the hypothesis under
which `exists_hasSum_blockTrace` applies.

**Simultaneous projections.** For each trace class \(T\),
`exists_hasSum_blockTrace` produces bounded maps \(\ell_i^T:V\to F_i\)
extending \(p_i\) such that
\(\sum_i\operatorname{tr}_{F_i}(\ell_i^TT|_{F_i})=\operatorname{tr}T\).
The statement requires one family \(\ell_i\), chosen before the operator,
which serves all trace class operators simultaneously; the weighted formula
below is then derived from the ordinary formula applied to a second
operator, with the same \(\ell_i\). The proof first applies
`exists_hasSum_blockTrace` to \(T=0\) (trace class by `isTraceClass_zero`)
and keeps only its family \(\ell_i\). For an arbitrary trace class \(U\),
the family \(\ell_i^U\) agrees with \(\ell_i\) on the dense subspace \(F\),
where both equal \(p_i\); two continuous maps that agree on a dense set are
equal (`Continuous.ext_on`). So \(\ell_i^U=\ell_i\), and
\[
  \sum_i\operatorname{tr}_{F_i}(U_i)=\operatorname{tr}U
\]
holds for every trace class \(U\) with the single family \(\ell_i\). This
is the first formula of `HasKTypeTraceExpansion`.

**Role of the equivariance of the weight.** Let \(W\) be a
\(K\)-intertwiner of \(F\), and suppose `HasFiniteWeightedTrace` holds for
\(U\) with weight \(F\hookrightarrow V\) composed with \(W\) and value
\(c\). This gives a trace class \(L\) on \(V\) with
\(\operatorname{tr}L=c\), and for every \(x\in V\) we have \(Ux\in F\) and
\(Lx=W(Ux)\). Through `Representation.IntertwiningMap.equivLinearMapAsModule`,
\(W\) is an endomorphism of \(F\) as a module over the group algebra, so
by `KFiniteDual.blockProj_comm` it commutes with every isotypic projection:
\(p_iW=Wp_i\) (the private lemma `comm_proj`). Since \(Ux\in F\), we have
\(\ell_i(Ux)=p_i(Ux)\), and likewise \(\ell_i(Lx)=p_iW(Ux)\) because
\(W(Ux)\in F\). For \(x\in F_i\), the commutation \(p_iW=Wp_i\) and the
idempotence of \(p_i\) give
\[
  \ell_iLx=p_iW(Ux)=Wp_ip_i(Ux)=p_iWp_i(Ux)=p_iW\,\ell_iUx=W_iU_ix .
\]
The private lemma `action_weight_eq` proves this identity of operators
\(L_i=W_iU_i\) on \(F_i\). For a weight that is not equivariant, writing
\(Ux=\sum_jp_jUx\) shows that \(L_ix=W_iU_ix+\sum_{j\neq i}p_iWp_jUx\):
the block of \(L\) then also contains the off-diagonal parts \(p_iWp_j\)
of the weight and is in general not the product of the diagonal blocks
\(W_i\) and \(U_i\). Substituting \(L_i=W_iU_i\) in the
first formula applied to \(L\) gives
\[
  c=\operatorname{tr}L=\sum_i\operatorname{tr}_{F_i}(L_i)
   =\sum_i\operatorname{tr}_{F_i}(W_iU_i),
\]
whose summands are `weightedBlock (weightOnType pᵢ W) (actionOnType _ ℓᵢ U)`.
No bounded extension of \(W\) to \(V\) is used: \(W\) acts only on the
values of \(U\), which lie in \(F\).

## The real reductive group

`kTypeTrace` applies `expansion` to the maximal compact subgroup \(K\) of
the real reductive group, with its probability Haar measure
`RealReductiveGroup.maximalCompactHaar`, to the restriction of the Hilbert representation
\(\pi\) to \(K\) (jointly continuous by `continuous_action_maximalCompact`),
and to the space \(F\) of \(K\)-finite vectors with the representation
`FiniteVectors.representation`. Its hypotheses are verified as follows.

* *Density.* The Harish-Chandra space is dense
  (`dense_harishChandraSpace`), and under the admissibility hypothesis
  `IsAdmissibleLC π.action K` of the statement it equals the space of
  \(K\)-finite vectors (`harishChandraSpace_eq_kFiniteVectors`). This is the
  second place where admissibility enters.
* *Finiteness.* A \(K\)-finite vector of \(\pi\) is finite for the
  representation on \(F\), because the inclusion of \(F\) is an injective
  intertwining map (`FiniteVectors.isFiniteVector_map_iff`,
  `FiniteVectors.inclusion_injective`).
* *Algebraic admissibility.* `isAdmissibleGKModule_of_submodule_of_isAdmissibleLC`
  derives `IsAdmissibleGKModule` for the representation on \(F\) from
  `IsAdmissibleLC`: the intertwiners from a finite-dimensional continuous
  representation into \(F\) inject into those into \(\pi\), which form a
  finite-dimensional space.
