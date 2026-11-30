# Independence of the Lagrangian induction of the Lagrangian subgroup

This module proves, on objects, the second half of the independence
statement in part (1) of Proposition 3.10 of Kaplan, Lapid and Zou (see
Sources): up to isomorphism, the Lagrangian induction does not depend on
the Lagrangian subgroup. It formalizes the operator
\(T_{L,L'}\) of the source's proof and the identity
\(T_{L',L}\circ T_{L,L'}=\#((L\cap L')\backslash L)\). All
representations are complex representations of groups without
topology, on arbitrary complex vector spaces.

Let \(G\) be a group and \(A\), \(H\), \(N\) subgroups of \(G\) forming
a special pair (`h : IsSpecialPair A H N`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`; \(G\) plays the role
of the source's \(A\)-covering and \(A\) of its kernel). Let \(L\) and
\(L'\) be subgroups of \(G\) with \(L\le N\) (`hLN`) and \(L'\le N\)
(`hL'N`) that are Lagrangian in \(N\)
(`hLag : IsLagrangian (L.subgroupOf N)` and
`hLag' : IsLagrangian (L'.subgroupOf N)`, module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`: the
centralizer in \(N\) is the subgroup itself), and let
\(\theta\colon L\to\mathbb C^\times\) and
\(\theta'\colon L'\to\mathbb C^\times\) be characters. Assume that
\(A\) is central (`hAc : A ≤ center G`), finite and cyclic
(`[IsCyclic A] [Finite A]`), that \(A\le L\) (`hAL`) and that
\(\theta\) is injective on \(A\) (`hθ`). If \(\theta'\) agrees with
\(\theta\) on \(Z(N)=N\cap Z_G(N)\) (`hθθ'`), then for every
representation \(\tau\) of \(H\) that is locally-\(\theta\) on
\(L\cap H\) (`hτ`) there is an isomorphism
\[
\operatorname{Ind}_{LH}^{G}\tau[\theta]\cong
\operatorname{Ind}_{L'H}^{G}\tau[\theta']
\]
(`lagrangianInductionEquivOfIsLagrangian`); here \(\tau\) is
locally-\(\theta'\) on \(L'\cap H\) by
`IsSpecialPair.locallyCharacterCompatible_of_isLagrangian`. When
\(\theta\) and \(\theta'\) agree on all of \(L\cap L'\) and \(\tau\) is
also locally-\(\theta'\) on \(L'\cap H\) (`hτ'`), the isomorphism
`lagrangianInductionTransferEquiv` is the operator \(T_{L,L'}\)
itself; it needs `h`, `hLN`, `hLag`, `hL'N`, `hLag'`, `hτ`, `hτ'`,
`hAc`, `[Finite A]`, `hAL`, `hθ` and agreement on \(L\cap L'\), and
not the cyclicity of \(A\).

The Lagrangian extension \(\tau[\theta]\) (a representation of
\(L\sqcup H=LH\)) and the Lagrangian induction
\(\operatorname{Ind}_{LH}^G\tau[\theta]\) are `lagrangianExtension` and
`lagrangianInduction` of the module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`; induction is
Mathlib's coinduction `Representation.coind`, whose space
`coindV (L ⊔ H).subtype τ[θ]` consists of the functions
\(f\colon G\to V\) with \(f(xg)=\tau[\theta](x)f(g)\) for \(x\in LH\),
and \(G\) acts by right translation.
`LocallyCharacterCompatible L H θ τ` (module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`) says
that every vector is killed by a power of all the operators
\(\tau(z)-\theta(z)\), \(z\in L\cap H\), with an exponent common to all
\(z\). Commutators are Mathlib's
\(⁅x,y⁆=xyx^{-1}y^{-1}\), the source's convention. The sections below
list, for each result, which of the hypotheses it uses.

## Finite-order operators and the kernel

- `apply_eq_smul_of_pow_eq_one`: for a complex vector space \(V\), an
  endomorphism \(X\) with \(X^n=1\) for some \(n\neq0\), a scalar \(a\)
  and a vector \(v\) with \((X-a)^m v=0\) for some \(m\), one has
  \(Xv=av\). The endomorphism \(X\) is semisimple since it is
  annihilated by the separable polynomial \(t^n-1\) (Mathlib's
  `Module.End.isSemisimple_of_squarefree_aeval_eq_zero`), so its
  generalized eigenspaces are eigenspaces. The same semisimplicity
  argument is the Library's
  `Langlands.BlockSumParameter.isSemisimple_of_pow_eq_one` (module
  `Langlands.Weil.Local.BlockSumParameter`, whose imports concern local
  Weil groups); this module does not import it.
- `apply_eq_smul_of_mem_kernel` (`h`, `hτ`, `hAL`, `[Finite A]`): for
  \(a\in A\), \(\tau(a)v=\theta(a)v\) for every \(v\), since
  \(\tau(a)^{|A|}=1\) and \(v\) is a generalized
  \(\theta(a)\)-eigenvector of \(\tau(a)\).
- `lagrangianExtension_inclusion_kernel` (`h`, `hLN`, `hLag`, `hτ`,
  `hAL`, `[Finite A]`): the same for \(\tau[\theta]\), which restricts
  to \(\tau\) on \(H\supseteq A\) (`lagrangianExtension_inclusion_right`).

## Comparing the two extensions

Here `h`, `hLN`, `hLag`, `hL'N`, `hLag'` are assumed, \(\tau\) is
locally-\(\theta\) on \(L\cap H\) (`hτ`) and locally-\(\theta'\) on
\(L'\cap H\) (`hτ'`).

- `commute_lagrangianExtension`: the operators \(\tau[\theta](p)\),
  \(p\in L\), and \(\tau[\theta'](q)\), \(q\in L'\), commute. With
  \(d=[G:H]\), they are scalar multiples of unipotent \(d\)-th roots of
  \(\theta(p^d)^{-1}\tau(p^d)\) and \(\theta'(q^d)^{-1}\tau(q^d)\)
  (`locallyCharacterExtension_inclusion_left`), and
  \(\tau(p^d)\), \(\tau(q^d)\) commute because \(p^d\in H\cap N\)
  centralizes \(N\) (`IsSpecialPair.inf_le_centralizer_right`, Lemma 3.9
  (1)); roots of commuting operators commute (`commute_unipotentRoot`,
  module `Langlands.Covering.KazhdanPatterson.LocallyUnipotentRoot`).
- `lagrangianExtension_inclusion_left_eq` (also `hθθ'`: \(\theta'\)
  agrees with \(\theta\) on \(L\cap L'\)): \(\tau[\theta](x)=
  \tau[\theta'](x)\) for \(x\in L\cap L'\).

## The operator T_{L,L'}

Here `h`, `hLN`, `hLag`, `hL'N`, `hLag'`, `hτ`, `hτ'` and `hθθ'`
(agreement on \(L\cap L'\)) are assumed, together with an enumeration
`[Fintype (L' ⧸ L.subgroupOf L')]` of the cosets of \(L\cap L'\) in
\(L'\). Since \(L'\) is commutative, its left and right cosets of
\(L\cap L'\) are the same.

- `transferTerm` (with `transferTerm_apply`): for \(\gamma\in L'\), the
  linear map sending \(f\in\operatorname{Ind}_{LH}^G\tau[\theta]\) to the
  function \(g\mapsto\tau[\theta'](\gamma^{-1})f(\gamma g)\).
- `transferTerm_mul_of_mem` and `transferTerm_eq_of_mk_eq`: the term
  depends only on the coset \(\gamma(L\cap L')\). For
  \(\delta\in L\cap L'\), \(f(\gamma\delta g)=f(\delta\gamma g)=
  \tau[\theta](\delta)f(\gamma g)\), and \(\tau[\theta](\delta)=
  \tau[\theta'](\delta)\) cancels against
  \(\tau[\theta'](\delta^{-1})\).
- `transferFun` (with `transferFun_apply`): the sum of the terms over
  the cosets \(q\), each evaluated at the representative `q.out` chosen
  by Mathlib's `Quotient.out`.
- `transferFun_mul_left`: \(T_{L,L'}f(lg)=\tau[\theta'](l)\,
  T_{L,L'}f(g)\) for \(l\in L'\). Multiplication by \(l\) permutes the
  cosets, and the representative of \(lq\) may be replaced by
  \(l\cdot\)`q.out` by the previous item.
- `transferFun_mul_left_right`: \(T_{L,L'}f(\eta g)=\tau(\eta)\,
  T_{L,L'}f(g)\) for \(\eta\in H\), since \(N\) centralizes \(H\) and
  both extensions restrict to \(\tau\) on \(H\).
- `transferFun_mem`: \(T_{L,L'}f\in
  \operatorname{Ind}_{L'H}^G\tau[\theta']\), since every element of
  \(L'\sqcup H\) is a product \(l\eta\) with \(l\in L'\), \(\eta\in H\)
  (`commutingProductHom_surjective`, module
  `Langlands.Covering.KazhdanPatterson.CentralCharacterExtension`).
- `transferMap` (with `transferMap_apply`): the linear map
  \[
  T_{L,L'}\colon\operatorname{Ind}_{LH}^G\tau[\theta]\to
  \operatorname{Ind}_{L'H}^G\tau[\theta'],\qquad
  T_{L,L'}f(g)=\sum_{\gamma}\tau[\theta'](\gamma)^{-1}f(\gamma g),
  \]
  the sum over the chosen representatives \(\gamma\) of the cosets of
  \(L\cap L'\) in \(L'\).
- `transferMap_comp_coind`: \(T_{L,L'}\) commutes with the right
  translations by \(G\), so it is an intertwining operator.

## The composition T_{L',L} ∘ T_{L,L'}

Here, in addition, `hAc` is assumed, and `[Finite A]`, `hAL`, `hθ`
where stated.

- The homomorphism \(L\to A\), \(b\mapsto⁅x,b⁆\) for \(x\in G\), is
  the Library's `mixedCommutatorLeft hAc (h.commutator_mem_of_le hLN) x`
  (module `Langlands.Covering.KazhdanPatterson.SpecialPairDuality`, with
  `coe_mixedCommutatorLeft` for its value in \(G\)); the commutators lie
  in \(A\) by `IsSpecialPair.commutator_mem_of_le`, since \(L\le N\).
- `transferTerm_comp_apply` (`[Finite A]`, `hAL`): for \(a\in L'\),
  \(b\in L\),
  \[
  \tau[\theta](b)^{-1}\tau[\theta'](a)^{-1}f(abg)=
  \theta(⁅a,b⁆)\,\tau[\theta'](a)^{-1}f(ag).
  \]
  Indeed \(abg=⁅a,b⁆\,b\,ag\) with \(⁅a,b⁆\in A\le L\), so
  \(f(abg)=\theta(⁅a,b⁆)\tau[\theta](b)f(ag)\) by
  `lagrangianExtension_inclusion_kernel`, and \(\tau[\theta](b)\)
  commutes with \(\tau[\theta'](a)^{-1}\)
  (`commute_lagrangianExtension`).
- `sum_mixedCommutatorLeft_eq_zero` (`hAL`, `hθ`, an enumeration
  `[Fintype (L ⧸ L'.subgroupOf L)]`): for \(a\in L'\) not in \(L\),
  \(\sum_{p}\theta(⁅a,p⁆)=0\), the sum over chosen representatives \(p\)
  of the cosets of \(L\cap L'\) in \(L\). The map
  \(p\mapsto\theta(⁅a,p⁆)\) is a character of \(L\) trivial on
  \(L\cap L'\) (since \(L'\) is commutative); it is nontrivial because
  \(a\notin L=N\cap Z_G(L)\) (`inf_centralizer_eq_of_isLagrangian`)
  gives \(b\in L\) with \(⁅a,b⁆\neq1\), and \(\theta\) is injective on
  \(A\). A nontrivial character of the finite group
  \(L/(L\cap L')\) sums to zero (Mathlib's `sum_hom_units_eq_zero`).
- `transferMap_transferMap` (`[Finite A]`, `hAL`, `hθ`, both
  enumerations): \(T_{L',L}\circ T_{L,L'}f=\#(L/(L\cap L'))\,f\).
  After `transferTerm_comp_apply` and exchanging the sums, the
  coefficient of the term of a coset of \(L\cap L'\) in \(L'\) is
  \(\sum_p\theta(⁅a,p⁆)\) for its representative \(a\): zero unless the
  coset is \(L\cap L'\), and \(\#(L/(L\cap L'))\) for the coset
  \(L\cap L'\), whose term is \(f\) by `transferTerm_eq_of_mk_eq`.
- `finite_quotient_subgroupOf` (`h`, `hLag`, `hL'N` only): \(L\cap L'\)
  has finite index in \(L'\), since it contains \(H\cap L'\)
  (`IsSpecialPair.inf_le_of_isLagrangian`) and \(H\) has finite index
  in \(G\).
- `lagrangianInductionTransferEquiv` (`[Finite A]`, `hAL`, `hθ`): the
  isomorphism \(T_{L,L'}\colon\operatorname{Ind}_{LH}^G\tau[\theta]\cong
  \operatorname{Ind}_{L'H}^G\tau[\theta']\) of representations of \(G\),
  with inverse \(\#(L'/(L\cap L'))^{-1}T_{L',L}\). The enumerations are
  taken from `finite_quotient_subgroupOf`. The same identity with the
  roles exchanged applies because \(A\le L'\)
  (`IsSpecialPair.le_of_isLagrangian`) and \(\theta'\) agrees with
  \(\theta\) on \(A\le L\cap L'\), so \(\theta'\) is injective on \(A\).

## Characters agreeing on Z(N)

Here `h`, `hLN`, `hLag`, `hL'N`, `hLag'` are assumed where they are
used.

- `IsSpecialPair.locallyCharacterCompatible_of_isLagrangian` (`h`,
  `hLag`, `hL'N`): if \(\theta'(x)=\theta(x)\) for every \(x\in L\cap
  L'\) that commutes with every element of \(N\), a representation of
  \(H\) that is locally-\(\theta\) on \(L\cap H\) is locally-\(\theta'\)
  on \(L'\cap H\). An element of \(L'\cap H\) lies in \(H\cap N\), which
  is contained in \(L\) (`IsSpecialPair.inf_le_of_isLagrangian`) and
  centralizes \(N\) (`IsSpecialPair.inf_le_centralizer_right`).
- `exists_extend_character_of_isLagrangian` (`hL'N`, `hLag'`): the
  restriction of \(\theta\) to \(L\cap L'\) extends to a character of
  \(L'\). Since \(L'\) is commutative, this is the Library's
  `Langlands.CommutatorTwistModel.exists_extend_character` (module
  `Langlands.Representation.CommutatorTwistModel`) with the trivial
  subgroup in the role of its subgroup containing all commutators.
- `lagrangianInductionEquivOfIsLagrangian` (`h`, `hLN`, `hLag`, `hL'N`,
  `hLag'`, `hAc`, `[IsCyclic A]`, `[Finite A]`, `hAL`, `hθ`, `hτ`, and
  `hθθ'`: \(\theta'(x)=\theta(x)\) for every \(x\in L\cap L'\) commuting
  with every element of \(N\), that is, on \(Z(N)\), which lies in
  \(L\cap L'\) by `mem_of_mem_center_of_isLagrangian`): the isomorphism
  of the opening paragraph. Let \(\theta''\) be a character of \(L'\)
  extending \(\theta|_{L\cap L'}\). Then
  `lagrangianInductionTransferEquiv` gives
  \(\operatorname{Ind}_{LH}^G\tau[\theta]\cong
  \operatorname{Ind}_{L'H}^G\tau[\theta'']\). The characters
  \(\theta''\) and \(\theta'\) of \(L'\) agree on \(Z(N)\le L\cap L'\),
  and \(\theta''\) is injective on \(A\), so
  `lagrangianInductionEquivOfEqOn` (module
  `Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence`,
  the independence of the character) gives
  \(\operatorname{Ind}_{L'H}^G\tau[\theta'']\cong
  \operatorname{Ind}_{L'H}^G\tau[\theta']\).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- §3.3, printed p. 1049 (PDF p. 9): \(A\) is a finite cyclic group and
  \(G\) an \(A\)-covering, a central extension of the base group by
  \(A\); a character is genuine if its restriction to \(A\) is
  faithful.
- §3.4, printed p. 1051 (PDF p. 11): characters \(\chi_i\) of subgroups
  \(H_i\) "are *consistent* if they agree on the intersection
  \(H_1\cap H_2\)".
- Proof of Proposition 3.10, printed pp. 1052–1053 (PDF pp. 12–13): "To
  show independence of \(L\), suppose that \(L'\) is another Lagrangian
  subgroup of \(N\) and \(\theta'\) is a character of \(L'\) extending
  \(\chi\psi\). By the above, we may assume without loss of generality
  that \(\theta'\) is consistent with \(\theta\). In this case,
  \(\tau[\theta](\gamma)=\tau[\theta'](\gamma)\) for every
  \(\gamma\in L\cap L'\), and
  \[
  T_{L,L'}:\operatorname{Ind}_{LH}^G\tau[\theta]\rightarrow
  \operatorname{Ind}_{L'H}^G\tau[\theta'],\ \
  f\mapsto\sum_{\gamma\in(L\cap L')\backslash L'}
  \tau[\theta'](\gamma)^{-1}(f(\gamma\cdot))
  \]
  defines an intertwining operator. Moreover, it is clear from the
  definition (3.6) that the operators \(\tau[\theta](\gamma)\),
  \(\gamma\in L\) and \(\tau[\theta'](\gamma')\), \(\gamma'\in L'\)
  pairwise commute. Therefore,
  \[
  T_{L',L}\circ T_{L,L'}f(g)=\sum_{\gamma'\in(L\cap L')\backslash L'}
  \tau[\theta'](\gamma')^{-1}\sum_{\gamma\in(L\cap L')\backslash L}
  \tau[\theta](\gamma)^{-1}f(\gamma'\gamma g)
  =\sum_{\gamma'\in(L\cap L')\backslash L'}\tau[\theta'](\gamma')^{-1}
  \sum_{\gamma\in(L\cap L')\backslash L}\psi([\gamma,\gamma'])^{-1}
  f(\gamma'g)=\#((L\cap L')\backslash L)f(g).
  \]
  Thus, up to natural equivalence,
  \(\operatorname{LI}^{G,\chi}_{H,\psi}\) is independent of the choice
  of \(L\)."

Correspondence and differences:

- Consistency of \(\theta'\) with \(\theta\) is the hypothesis `hθθ'`
  of the section on \(T_{L,L'}\) (agreement on \(L\cap L'\)). The
  source's reduction "by the above" to this case is carried out in
  `lagrangianInductionEquivOfIsLagrangian` as described there: the
  extension \(\theta''\) of \(\theta|_{L\cap L'}\) to \(L'\) is
  obtained from `exists_extend_character_of_isLagrangian`, and the
  passage from \(\theta''\) to \(\theta'\) is the independence of the
  character. A character of \(L'\) extending \(\chi\psi\) on
  \(Z(N)=(N\cap Z(G))(N\cap H)\) is one that agrees with \(\theta\) on
  \(Z(N)\), which is the hypothesis `hθθ'` of that result.
- The coefficient \(\psi([\gamma,\gamma'])^{-1}\) of the source, for
  \(\gamma\in L\), \(\gamma'\in L'\), is \(\theta(⁅\gamma',\gamma⁆)\)
  here, since \([\gamma,\gamma']^{-1}=⁅\gamma',\gamma⁆\) lies in
  \(A\le N\cap H\), where \(\psi\) and \(\theta\) agree. That \(A\) acts
  through \(\tau\) and \(\tau[\theta]\) by \(\theta\) is derived here
  from local \(\theta\)-ness and the finiteness of \(A\)
  (`apply_eq_smul_of_mem_kernel`); the vanishing of the sum over
  \(\gamma\) for \(\gamma'\notin L\), used without comment in the
  source, is `sum_mixedCommutatorLeft_eq_zero`.
- The sums run over chosen representatives of the cosets; the
  independence of the representatives
  (`transferTerm_eq_of_mk_eq`) is implicit in the source.
- The hypotheses `hτ'` and `hAL` and the finiteness of the cosets hold
  automatically in the source's setting: \(\tau\) lies in
  \(M_\psi(H)\), \(A\le Z(N)\le L\) (`IsSpecialPair.le_of_isLagrangian`
  derives `hAL` from `hAc`), and `finite_quotient_subgroupOf`.
  `lagrangianInductionEquivOfIsLagrangian` assumes only `hτ`.
- The isomorphism is constructed for each \(\tau\); its naturality in
  \(\tau\) (the source's natural equivalence) is not formalized.
- The groups carry no topology and the representations no smoothness
  condition. Induction is coinduction; \(LH\) and \(L'H\) have finite
  index in \(G\).
