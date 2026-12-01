# Coinduction across a commuting abelian subgroup as a sum of extensions

This module formalizes part (3) of Lemma 3.4 of Kaplan, Lapid and Zou,
formula (3.5) (see Sources). Let \(G\) be a group and \(Z\), \(H\)
subgroups with \(Z\le\) `Subgroup.centralizer H` (`hZH`) and
\(Z\le\) `Subgroup.centralizer Z` (`hZZ`, so \(Z\) is commutative), with
\(Z\cap H\) of finite index in \(Z\) (`[(H.subgroupOf Z).FiniteIndex]`).
Let \(d\neq0\) (`hd`) be a natural number with \(z^d\in H\) for every
\(z\in Z\) (`hdH`). Let \(\theta\colon Z\to\mathbb C^\times\) be a
character and \(\tau\) a representation of \(H\) on a complex vector
space \(V\) that is locally-\(\theta\) on \(Z\cap H\): each vector is
killed by some power of \(\tau(z)-\theta(z)\), the same power for all
\(z\in Z\cap H\) (`hτ : LocallyCharacterCompatible Z H θ τ`). Then
`coindExtensionsEquiv` is an isomorphism of representations of
\(Z\sqcup H=ZH\)
\[
\operatorname{coind}_H^{Z\sqcup H}\tau\;\simeq\;
\bigoplus_{\theta'}\tau[\theta'],
\]
where \(\theta'\) runs over the characters of \(Z\) that agree with
\(\theta\) on \(Z\cap H\) (the subtype
`{θ' : Z →* ℂˣ // ∀ z : Z, (z : G) ∈ H → θ' z = θ z}`) and
\(\tau[\theta']\) is the extension `locallyCharacterExtension Z H hZH hZZ
hd hdH θ' τ _` of the module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`
(Lemma 3.4 (1)): the unique extension of \(\tau\) to \(Z\sqcup H\) that
is locally-\(\theta'\) on \(Z\). Its local-\(\theta'\) hypothesis on
\(Z\cap H\) is `hτ.congr`, by the Library's
`LocallyCharacterCompatible.congr`. The coinduction is Mathlib's
`τ.coind (Subgroup.inclusion le_sup_right)`: \(Z\sqcup H\) acts by right
translation on the functions \(f\colon Z\sqcup H\to V\) with
\(f(hx)=\tau(h)f(x)\) for \(h\in H\). The direct sum is Mathlib's
`Representation.directSum`. The inverse isomorphism sends \(v\) in the
summand \(\tau[\theta']\) to the function
\(g\mapsto\tau[\theta'](g)v\) (`coindExtensionsEquiv_symm_lof`).

All representations are complex representations of groups without
topology, on arbitrary complex vector spaces. The sections below list,
for each result, which of the hypotheses it uses. The declarations that
use the direct sum's canonical maps (`sumExtensionCoindMap`,
`sumExtensionCoindMap_bijective`, `coindExtensionsEquiv`,
`coindExtensionsEquiv_symm_lof`) take decidable equality of characters
from classical logic (`open scoped Classical`).

## Commutation and the coinduction on Z ∩ H

Here `hZH` and `hZZ` are assumed, and finite index and `hτ` where
stated.

- `inclusion_left_mul_comm`: every \(z\in Z\) commutes in
  \(Z\sqcup H\) with every element, written as a product \(z'h'\) by the
  Library's surjective product map `commutingProductHom_surjective`.
- `coind_inclusion_sub_pow_apply`: for \(z\in Z\cap H\), a scalar \(c\)
  and \(m\ge0\), the operator
  \((\operatorname{coind}(z)-c)^m\) acts pointwise on functions:
  \(((\operatorname{coind}(z)-c)^mf)(x)=(\tau(z)-c)^m(f(x))\), since
  \(f(xz)=f(zx)=\tau(z)f(x)\).
- `locallyCharacterCompatible_coind_inclusion` (finite index, `hτ`):
  the coinduction is locally-\(\theta\) on \(Z\cap H\), with an exponent
  common to all \(z\in Z\cap H\). For a function \(f\), choose for each
  coset \(q\in Z/(Z\cap H)\) a representative \(z_q\) and an exponent
  for \(f(z_q)\) by `hτ`, and take the maximum \(m\) over the finitely
  many cosets. Every \(x\in Z\sqcup H\) is \(kz_q\) with \(k\in H\), so
  \(f(x)=\tau(k)f(z_q)\), and \((\tau(z)-\theta(z))^m\) commutes with
  \(\tau(k)\).

## Maps from the extensions

From here on `hd` and `hdH` are assumed as well; \(\theta'\) is a
character of \(Z\) such that \(\tau\) is locally-\(\theta'\) on
\(Z\cap H\) (`hτ'`).

- `extensionCoindMap`: the intertwining map from \(\tau[\theta']\) to
  the coinduction sending \(v\) to \(g\mapsto\tau[\theta'](g)v\). It
  lands in the coinduced space because \(\tau[\theta']\) restricts to
  \(\tau\) on \(H\) (the Library's
  `locallyCharacterExtension_inclusion_right`).
  `extensionCoindMap_apply` evaluates it, and
  `extensionCoindMap_apply_one` shows that evaluation at \(1\) is a left
  inverse.
- `extensionCoindMap_mem_characterPart`: its image lies in the
  \(\theta'\)-part along \(Z\) (`characterPart` of the module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction`), by
  the Library's `map_mem_characterPart` and
  `isLocallyCharacter_locallyCharacterExtension`.
- `supCharacterPart` (`hZH`, `hZZ` only): for a representation \(\pi\)
  of \(Z\sqcup H\) and a character \(\theta'\) of \(Z\), the
  \(\theta'\)-part along \(Z\) as a subrepresentation; \(\pi(g)\)
  commutes with every \(\pi(z)\), \(z\in Z\), by
  `inclusion_left_mul_comm`.
- `map_apply_eq_locallyCharacterExtension`: let \(\pi\) be a
  representation of \(Z\sqcup H\) on a complex vector space \(W\) that is
  locally-\(\theta'\) on \(Z\) (`hπ`) and \(e\) an intertwining map from
  the restriction of \(\pi\) to \(H\) to \(\tau\). Then
  \(e(\pi(g)w)=\tau[\theta'](g)(e(w))\). By the Library's
  `eq_locallyCharacterExtension_restriction`, \(\pi\) is the extension of
  its restriction to \(H\), and by `locallyCharacterExtensionMap` the map
  \(e\) intertwines the two extensions.
- `extensionCoindMap_apply_one_eq`: every \(f\) in the
  \(\theta'\)-part of the coinduction is the image of \(f(1)\), that is,
  \(f(g)=\tau[\theta'](g)f(1)\). Apply the previous item to the
  subrepresentation `supCharacterPart`, which is locally-\(\theta'\) on
  \(Z\) by the definition of the part (with the Library's
  `coe_subrep_sub_pow_apply`), and to evaluation at \(1\), which
  intertwines its restriction to \(H\) with \(\tau\) because
  \(f(h)=\tau(h)f(1)\).

## The decomposition

Here all hypotheses of the opening statement are assumed, except that
`sumExtensionCoindMap` does not use finite index.

- `iSup_characterPart_coind_eq_top`: the \(\theta'\)-parts of the
  coinduction, \(\theta'\) agreeing with \(\theta\) on \(Z\cap H\), span
  it. This is the Library's `iSup_characterPart_eq_top` (the abelian case
  of (2.3b), module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterDecomposition`)
  applied in the group \(Z\sqcup H\) to the subgroups
  `Z.subgroupOf (Z ⊔ H)` and `H.subgroupOf (Z ⊔ H)`, which are
  identified with \(Z\) and \(H\) by Mathlib's
  `Subgroup.subgroupOfEquivOfLe`; its local-\(\theta\) hypothesis is
  `locallyCharacterCompatible_coind_inclusion`.
- `sumExtensionCoindMap`: the intertwining map from
  \(\bigoplus_{\theta'}\tau[\theta']\) to the coinduction: Mathlib's
  `DirectSum.lmap` of the maps `extensionCoindMap` with codomain
  restricted to the \(\theta'\)-parts, followed by
  `DirectSum.coeLinearMap` of the parts.
- `sumExtensionCoindMap_bijective`: the parts are independent (the
  Library's `iSupIndep_characterPart`, since the elements of \(Z\)
  commute, restricted to the subtype of characters) and span, so the
  coinduction is their internal direct sum (Mathlib's
  `DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top`). Each
  codomain-restricted map is injective by `extensionCoindMap_apply_one`
  and surjective by `extensionCoindMap_apply_one_eq`, so `DirectSum.lmap`
  of them is bijective (Mathlib's `DirectSum.lmap_injective` and
  `DirectSum.lmap_surjective`).
- `coindExtensionsEquiv`: the inverse of the isomorphism given by
  `sumExtensionCoindMap` and its bijectivity (Mathlib's
  `Representation.IntertwiningMap.ofBijective`), and
  `coindExtensionsEquiv_symm_lof`, the formula for its inverse stated
  above.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- §2, printed p. 1045 (PDF p. 5): for an abelian normal subgroup \(A\)
  of \(G\), a finite index subgroup \(B\) of \(A\) "which is normal in
  \(G\)" and a character \(\psi\) of \(B\), (2.3b)
  \(M_\psi(G)=\bigoplus_\chi M_\chi(G)\), \(\chi\) ranging over the
  \(G\)-orbits of the characters of \(A\) that extend a character in the
  \(G\)-orbit of \(\psi\).
- §3.1, printed p. 1045 (PDF p. 5): \(G\) is an \(\ell\)-group, \(H\) a
  normal subgroup of finite index and \(\Gamma=G/H\).
- Lemma 3.4 (3), printed p. 1047 (PDF p. 7): assume \(G=HL\) with
  \(L\le Z(G)\), and let \(\psi\) be a character of \(L\cap H\). For
  any locally-\(\psi\) representation \(\tau\) of \(H\) there is a
  natural isomorphism (3.5)
  \(\operatorname{Ind}_H^G\tau\simeq\bigoplus_\chi\tau[\chi]\), where
  \(\chi\) ranges over the extensions of \(\psi\) to \(L\), whose number
  is \([G:H]\).
- Proof of Lemma 3.4, printed pp. 1047–1048 (PDF pp. 7–8): for a
  representation \(\pi\) of \(G\),
  \(\operatorname{Ind}_H^G(\pi|_H)\simeq\bigoplus_\mu\pi\cdot\mu\), with
  \(\mu\) ranging over the characters of \(\Gamma\); "It follows that if
  \(\tau\in M_\psi(H)\), then the decomposition of
  \(\operatorname{Ind}_H^G\tau\) according to (2.3b) (with respect to
  \(B=H\cap L\subset A=L\)) is given by
  \(\operatorname{Ind}_H^G\tau\simeq\bigoplus_\chi\tau[\chi]\)".

Correspondence and differences:

- The module writes \(Z\) for \(L\) and \(Z\sqcup H\) for \(G=HL\); as
  in `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`,
  \(L\le Z(G)\) is expressed by `hZH` and `hZZ`. The character \(\psi\)
  of \(L\cap H\) does not appear separately: the module fixes one
  extension \(\theta\) of it, and the extensions of \(\psi\) are the
  characters \(\theta'\) of \(Z\) agreeing with \(\theta\) on \(Z\cap H\).
  The count \([G:H]\) of extensions is not formalized.
- The groups carry no topology and the representations no smoothness
  condition; coinduction from \(H\) plays the role of the full induction
  \(\operatorname{Ind}_H^G\). Instead of the finiteness of
  \(\Gamma\simeq L/(L\cap H)\), the module assumes that \(Z\cap H\) has
  finite index in \(Z\); normality of \(H\) is not assumed. The
  extensions take the uniform exponent \(d\) of the module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`, whose
  choice does not affect them (`locallyCharacterExtension_eq_of_exponent`
  there).
- The isomorphism is stated for each \(\tau\); its naturality in
  \(\tau\) is not stated.
- The argument is derived here. The source obtains (3.5) from the
  decomposition of \(\operatorname{Ind}_H^G(\pi|_H)\) by the characters
  of \(\Gamma\) and from (2.3b). The module instead decomposes the
  coinduction into its \(\theta'\)-parts along \(Z\) by the abelian case
  of (2.3b) and the independence of character parts, after proving that
  the coinduction is locally-\(\theta\) on \(Z\cap H\), and identifies
  each part with \(\tau[\theta']\) through part (1) of the lemma
  (uniqueness of the extension and the bijection on intertwining maps)
  and evaluation at \(1\).
