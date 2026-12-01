# Induction from H as a sum of Lagrangian inductions

This module formalizes the decomposition with which Kaplan, Lapid and
Zou prove part (2) of their Proposition 3.10 (see Sources). Let \(G\) be
a group and \(A\), \(H\), \(N\) subgroups of \(G\) forming a special
pair (`h : IsSpecialPair A H N`, module
`Langlands.Covering.KazhdanPatterson.SpecialPair`; \(G\) plays the role
of the source's covering group and \(A\) of the kernel of the
covering). Let \(L\) be a
subgroup of \(G\) with \(L\le N\) (`hLN`) that is Lagrangian in \(N\)
(`hLag : IsLagrangian (L.subgroupOf N)`, module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`: its
centralizer in \(N\) is \(L\)). Let
\(\theta\colon L\to\mathbb C^\times\) be a character and \(\tau\) a
representation of \(H\) on a complex vector space \(V\) that is
locally-\(\theta\) on \(L\cap H\): each vector is killed by some power
of \(\tau(z)-\theta(z)\), the same power for all \(z\in L\cap H\)
(`hτ : LocallyCharacterCompatible L H θ τ`, module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`). Then
`coindLagrangianInductionEquiv h hLN hLag θ τ hτ` is an isomorphism of
representations of \(G\)
\[
\operatorname{coind}_H^{G}\tau\;\simeq\;
\bigoplus_{\theta'}\operatorname{coind}_{L\sqcup H}^{G}\tau[\theta'],
\]
where \(\theta'\) runs over the characters of \(L\) that agree with
\(\theta\) on \(L\cap H\) (the subtype
`{θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ H → θ' z = θ z}`) and the summand
of \(\theta'\) is the Lagrangian induction
`lagrangianInduction h hLN hLag θ' τ _` of the module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`: the
coinduction from \(L\sqcup H=LH\) to \(G\) of the extension
\(\tau[\theta']\) (`lagrangianExtension`) of \(\tau\) to \(L\sqcup H\).
Its local-\(\theta'\) hypothesis on \(L\cap H\) is `hτ.congr`, by the
Library's `LocallyCharacterCompatible.congr`. The inverse isomorphism
is, on the summand of \(\theta'\), the inclusion of function spaces: it
sends a function \(f\colon G\to V\) with
\(f(xg)=\tau[\theta'](x)f(g)\) for \(x\in L\sqcup H\) to the same
function (`coindLagrangianInductionEquiv_symm_lof_apply`).

The left-hand side is Mathlib's coinduction
`τ.coind H.subtype`: \(G\) acts by right translation on the functions
\(f\colon G\to V\) with \(f(hg)=\tau(h)f(g)\) for \(h\in H\). The direct
sum is Mathlib's `Representation.directSum`. All representations are
complex representations of groups without topology, on arbitrary
complex vector spaces. The two declarations on the Lagrangian
decomposition take decidable equality of characters from classical logic
(`open scoped Classical`); the general results on direct sums take
`[DecidableEq ι]` as a hypothesis.

The module does not group the summands by the restriction of
\(\theta'\) to \(N\cap Z(G)\), and does not contain the multiplicity
\(d\), the count of characters, or naturality in \(\tau\) of part (2) of
the proposition.

## Coinduction from a subgroup of finite index and direct sums

Here \(K\) is a subgroup of a group \(G\), \(\iota\) a type with
decidable equality, and \(\sigma_i\) (\(i\in\iota\)) representations of
\(K\) on complex vector spaces \(W_i\). Finite index of \(K\)
(`[K.FiniteIndex]`) is assumed only where stated.

- `coindLof K σ i`: the linear map from the space of
  \(\operatorname{coind}_K^G\sigma_i\) to the space of
  \(\operatorname{coind}_K^G\bigoplus_j\sigma_j\) sending \(f\) to
  \(g\mapsto\iota_i(f(g))\), with \(\iota_i\) the inclusion
  `DirectSum.lof` of the \(i\)-th summand.
- `coindDirectSumMap K σ`: the intertwining map
  \[
  \bigoplus_i\operatorname{coind}_K^G\sigma_i\longrightarrow
  \operatorname{coind}_K^G\bigoplus_i\sigma_i
  \]
  of representations of \(G\) given on the \(i\)-th summand by
  `coindLof K σ i` (Mathlib's `DirectSum.toModule`);
  `coindDirectSumMap_lof` states this.
- `coindDirectSumMap_apply_apply`: for \(F\) in the direct sum,
  \(g\in G\) and \(j\in\iota\), the \(j\)-th component of the value at
  \(g\) of the image of \(F\) is the value at \(g\) of the \(j\)-th
  component of \(F\). The proof is by induction on \(F\)
  (`DirectSum.induction_on`).
- `coindDirectSumMap_injective`: the map is injective, by the previous
  item.
- `coindDirectSumMap_lof_extendByZero`: the map sends the \(i\)-th
  inclusion of the function supported on \(K\) with value \(x\in W_i\)
  at \(1\) (the Library's `Clifford.extendByZero K (σ i) x`, module
  `Langlands.Representation.Clifford.Coinduction`) to the function
  supported on \(K\) with value \(\iota_i(x)\) at \(1\).
- `coindDirectSumMap_surjective` (`[K.FiniteIndex]`): the map is
  surjective. Its range is stable under the translations by \(G\),
  because the map is intertwining, and contains, for every
  \(w\in\bigoplus_iW_i\), the function supported on \(K\) with value
  \(w\) at \(1\), by the previous item and additivity. By the Library's
  `Clifford.sum_coind_extendByZero`, every function \(f\) in the
  coinduction is the finite sum, over the cosets \(Kg_q\) of \(K\) with
  chosen representatives \(g_q\), of the translates by \(g_q^{-1}\) of
  the functions supported on \(K\) with value \(f(g_q)\) at \(1\).
- `coindDirectSumEquiv K σ` (`[K.FiniteIndex]`): the resulting
  isomorphism of representations of \(G\) (Mathlib's
  `Representation.IntertwiningMap.ofBijective`).

The Library's `Langlands.Aubert.General.inductionDirectSumMap` (module
`Langlands.Representation.Aubert.General.InductionCoproducts`) is the
corresponding comparison for the normalized induction functor
`normalizedInductionFunctor` of smooth representations of a topological
group along a semidirect decomposition \(P=MU\), surjective when the
left quotient by \(P\) is compact; it is stated for `SmoothRep`, not
for `Representation.coind` from a subgroup of finite index of a group
without topology.

## Coinduction along an inclusion

- `coindInclusionEquiv hTS τ`: for subgroups \(T\le S\) of \(G\)
  (`hTS`) and a representation \(\tau\) of \(T\) on a complex vector
  space, the coinduction of \(\tau\) along
  `Subgroup.inclusion hTS : T →* S` is isomorphic, by the identity on
  functions \(S\to V\), to the coinduction along the subtype of
  `T.subgroupOf S` of \(\tau\) composed with Mathlib's
  `Subgroup.subgroupOfEquivOfLe hTS`. The first form is the one of
  `coindExtensionsEquiv`, the second the one of the Library's
  `FiniteRep.coindTransEquiv`.

## The decomposition

Here `h`, `hLN`, `hLag`, \(\theta\), \(\tau\) and `hτ` are as in the
opening paragraph.

- `coindLagrangianInductionEquiv`: the composite of three isomorphisms
  of representations of \(G\).
  1. The inverse of the Library's transitivity of coinduction
     `FiniteRep.coindTransEquiv` (module
     `Langlands.VirtualRepresentation.ExactInductionTransitivity`) for
     \(H\le L\sqcup H\):
     \(\operatorname{coind}_H^G\tau\simeq
     \operatorname{coind}_{L\sqcup H}^G
     \operatorname{coind}_H^{L\sqcup H}\tau\).
  2. The coinduction from \(L\sqcup H\) to \(G\) (the Library's
     `Clifford.coindEquivOfEquiv`) of the isomorphism
     \(\operatorname{coind}_H^{L\sqcup H}\tau\simeq
     \bigoplus_{\theta'}\tau[\theta']\) of representations of
     \(L\sqcup H\): the inverse of `coindInclusionEquiv` followed by
     `coindExtensionsEquiv` of the module
     `Langlands.Covering.KazhdanPatterson.ExtensionCoinductionDecomposition`
     (Lemma 3.4 (3), formula (3.5) of the source) with \(Z=L\) and
     exponent \(d=[G:H]\). Its hypotheses hold by the Library's
     `IsSpecialPair.le_centralizer_of_le` (\(L\) centralizes \(H\)),
     `le_centralizer_self_of_isLagrangian` (\(L\) is commutative),
     `IsSpecialPair.index_ne_zero` and `IsSpecialPair.pow_index_mem`
     (\([G:H]\neq0\) and \(g^{[G:H]}\in H\)), and \(L\cap H\) has finite
     index in \(L\) because \(H\) has finite index in \(G\) (Mathlib's
     `Subgroup.instFiniteIndex_subgroupOf`). The summands of
     `coindExtensionsEquiv` are by definition the representations
     `lagrangianExtension h hLN hLag θ' τ _`.
  3. The inverse of `coindDirectSumEquiv (L ⊔ H)`, where \(L\sqcup H\)
     has finite index by the Library's `IsSpecialPair.finiteIndex_sup`:
     \(\operatorname{coind}_{L\sqcup H}^G\bigoplus_{\theta'}\tau[\theta']
     \simeq\bigoplus_{\theta'}
     \operatorname{coind}_{L\sqcup H}^G\tau[\theta']\).
- `coindLagrangianInductionEquiv_symm_lof_apply`: for \(f\) in the
  summand of \(\theta'\) and \(g\in G\), the value at \(g\) of the image
  of \(f\) under the inverse isomorphism is \(f(g)\). The inverse of
  step 3 sends \(f\) to \(g\mapsto\iota_{\theta'}(f(g))\)
  (`coindDirectSumMap_lof`); the inverse of step 2 sends this to the
  function whose value at \(g\) is the function
  \(x\mapsto\tau[\theta'](x)f(g)\) on \(L\sqcup H\)
  (`coindExtensionsEquiv_symm_lof`); and the inverse of step 1
  evaluates at \(1\in L\sqcup H\), which gives \(f(g)\)
  (`extensionCoindMap_apply_one`).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- Proposition 3.10, printed p. 1051 (PDF p. 11): "Assume that
  \((H,N)\) is a special pair in \(G\) with \([N:Z(N)]=d^2\),
  \(d\ge0\). Let \(\chi\) and \(\psi\) be consistent genuine characters
  of \(N\cap Z(G)=Z_N(G)\) and \(N\cap H\)". Part (2): for any
  \(\tau\in M_\psi(H)\) there is a natural isomorphism
  \(\operatorname{Ind}_H^G\tau\simeq d\cdot\bigoplus_{\chi'}
  \operatorname{LI}_{H,\psi}^{G,\chi'}\tau\), where \(\chi'\) ranges
  over the characters of \(N\cap Z(G)\) that are consistent with
  \(\psi\).
- Proof of Proposition 3.10, printed p. 1052 (PDF p. 12): the functor
  is defined using a Lagrangian subgroup \(L\) of \(N\) and a character
  \(\theta\) of \(L\) that extends the character \(\chi\psi\) of
  \(Z(N)\), by
  \(\operatorname{LI}_{H,\psi}^{G,\chi}\tau=
  \operatorname{Ind}_{LH}^G\tau[\theta]\).
- Proof of Proposition 3.10, printed p. 1053 (PDF p. 13): "Finally,
  using (3.5),
  \(\operatorname{Ind}_H^G\tau=\operatorname{Ind}_{LH}^G
  \operatorname{Ind}_H^{LH}\tau=\bigoplus_{\chi'}
  \operatorname{Ind}_{LH}^G\tau[\chi']\) where \(\chi'\) ranges over the
  characters of \(L\) extending \(\psi\). As we have already noted, up
  to isomorphism \(\operatorname{Ind}_{LH}^G\tau[\chi']\) depends only
  on the restriction of \(\chi'\) to \(Z(N)\). Part 2 follows since
  \(d=[L:Z(N)]\)."
- Lemma 3.4 (3), formula (3.5), printed p. 1047 (PDF p. 7):
  \(\operatorname{Ind}_H^G\tau\simeq\bigoplus_\chi\tau[\chi]\) for
  \(G=HL\) with \(L\le Z(G)\), where \(\chi\) ranges over the extensions
  of \(\psi\) to \(L\).

Correspondence and differences:

- `coindLagrangianInductionEquiv` is the displayed decomposition of
  p. 1053, the first of the two steps of the source's proof of part (2).
  The second step, that the summand depends up to isomorphism only on
  the restriction of \(\chi'\) to \(Z(N)\), and the resulting
  multiplicity \(d=[L:Z(N)]\), are not in this module.
- The character \(\psi\) of \(N\cap H=L\cap H\) does not appear
  separately: the module fixes a character \(\theta\) of \(L\), and the
  characters of \(L\) extending \(\psi\) are the characters \(\theta'\)
  agreeing with \(\theta\) on \(L\cap H\). The condition
  \(\tau\in M_\psi(H)\) is `hτ`. No genuineness of the characters is
  assumed, and \(A\) enters only through `IsSpecialPair`; the statement
  holds for all characters \(\theta\) of \(L\) and is in this respect an
  algebraic generalization of the source's.
- The groups carry no topology and the representations no smoothness
  condition; coinduction plays the role of the source's induction
  \(\operatorname{Ind}\) from a subgroup of finite index. The
  hypothesis \([N:Z(N)]=d^2\) is not used.
- The source's two equalities are isomorphisms here: transitivity of
  coinduction, and the fact that coinduction from the finite-index
  subgroup \(LH\) commutes with the direct sum over \(\theta'\). The
  second is used tacitly in the source; its proof in this module
  (`coindDirectSumEquiv`) is derived here from the coset decomposition
  of coinduced functions.
- The isomorphism is stated for each \(\tau\); its naturality in
  \(\tau\) is not stated.
