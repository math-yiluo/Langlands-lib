# Induction of locally-ψ representations from the stabilizer of ψ

This module formalizes Lemma 3.3 of Kaplan, Lapid and Zou (see Sources)
apart from the naturality of the equivalence, the statement on
square-integrability and the action of \(H\) on the summands of (3.3).
Let \(G\) be a group, \(H\) and \(L\) subgroups with \(L\) normal in
\(G\) (`[L.Normal]`), \(L\le H\) (`hLH`) and
\(L\le\) `Subgroup.centralizer H` (`hLZ`), so that \(L\) lies in the
center of \(H\). Let \(\psi\colon L\to\mathbb C^\times\) be a character
whose stabilizer \(G_\psi\) for the conjugation action, the subgroup
`characterStabilizer L ψ` of the module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`, satisfies
\(G_\psi\le H\) (`hψ`); by `le_characterStabilizer`, `hLZ` gives
\(H\le G_\psi\), so `hψ` says \(G_\psi=H\). Where stated, \(H\) has
finite index (`[H.FiniteIndex]`). Then:

- coinduction from \(H\) to \(G\) sends representations of \(H\) that
  are locally-\(\psi\) on \(L\) to locally-\(\psi\) representations of
  \(G\) (`isLocallyCharacterOrbit_coind`);
- for such a representation \(\tau\) of \(H\), the \(\psi\)-part of the
  restriction to \(H\) of its coinduction is isomorphic to \(\tau\)
  (`characterPartCoindEquiv`);
- every locally-\(\psi\) representation \(\pi\) of \(G\) is isomorphic
  to the coinduction of the \(\psi\)-part of its restriction to \(H\)
  (`coindCharacterPartEquiv`), and that \(\psi\)-part is locally-\(\psi\)
  (`isLocallyCharacter_restrictCharacterPart`);
- the underlying vector space of such a \(\pi\) is the internal direct
  sum of the translates of its \(\psi\)-part over the cosets of \(H\)
  (`isInternal_translates`): this is the decomposition of vector spaces
  underlying formula (3.3) of the source. The summands are subspaces;
  their stability under \(H\) and a decomposition of the restriction to
  \(H\) as a direct sum of representations are not stated.

All representations are complex representations of groups without
topology, on arbitrary complex vector spaces. Induction is Mathlib's
coinduction `Representation.coind H.subtype τ`: \(G\) acts by right
translation on the space `coindV H.subtype τ` of functions
\(f\colon G\to V\) with \(f(hx)=\tau(h)f(x)\) for \(h\in H\). The
sections below list, for each result, which of the hypotheses it uses.

## Character parts

Let \(\pi\) be a complex representation of a group \(K\) on \(V\),
\(j\colon Y\to K\) a homomorphism from a group \(Y\) and
\(\chi\colon Y\to\mathbb C^\times\) a character.

- `characterPart π j χ` is defined as the Library's generalized
  character space `fixedGeneralizedCharacterSpace π j χ ⊥` (module
  `Langlands.Representation.Exponents.SplitComponentWeights`) for the
  trivial subgroup \(\bot\) of \(K\). `mem_characterPart` shows that it
  is the subspace of vectors \(v\) for which there is \(m\) with
  \((\pi(j(y))-\chi(y))^m v=0\) for all \(y\in Y\): the trivial subgroup
  fixes every vector, and the Library's condition is the same with
  \(\chi(y)\) acting as the scalar multiple of the identity. For \(j\) an
  inclusion this is the space
  \(V^{(\chi)}=\bigcup_m\bigcap_a\ker(\pi(a)-\chi(a))^m\) of the source.
- `isLocallyCharacter_iff_characterPart_eq_top`: \(\pi\) is
  locally-\(\chi\) along \(j\) (`IsLocallyCharacter`, module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`)
  exactly when its \(\chi\)-part is all of \(V\).
- `characterPart_le_iInf_maxGenEigenspace`: the \(\chi\)-part lies in
  the intersection over \(y\) of the maximal generalized eigenspaces
  (Mathlib's `Module.End.maxGenEigenspace`) of \(\pi(j(y))\) for the
  eigenvalues \(\chi(y)\).
- `disjoint_characterPart`: the parts of two distinct characters meet
  only in \(0\), by Mathlib's `Module.End.disjoint_iInf_maxGenEigenspace`.
- `iSupIndep_characterPart`: if the elements \(j(y)\) commute pairwise,
  the parts of all characters are independent, by Mathlib's
  `Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo`.
- `map_mem_characterPart`: an intertwining map sends the \(\chi\)-part
  into the \(\chi\)-part.

## Restriction to H

Here only `hLZ` is assumed, and `hLH` where stated. For a representation
\(\pi\) of \(G\):

- `restrictCharacterPart H L hLZ ψ π` is the \(\psi\)-part of the
  restriction of \(\pi\) to \(L\), as a subrepresentation of the
  restriction of \(\pi\) to \(H\); it is \(H\)-stable because every
  \(\pi(h)\), \(h\in H\), commutes with every \(\pi(y)\), \(y\in L\).
- `isLocallyCharacter_restrictCharacterPart` (with `hLH`): as a
  representation of \(H\) it is locally-\(\psi\) along the inclusion
  \(L\to H\). The helper `coe_subrep_sub_pow_apply` computes powers of
  \(\pi(g)-c\) on a subrepresentation.

## Conjugation and local ψ-ness on G

Here \(L\) is normal in \(G\). `conjCharacter ψ g` (module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`) is
\(y\mapsto\psi(gyg^{-1})\).

- `apply_mem_characterPart_conj` and `map_characterPart_le`: \(\pi(g)\)
  maps the \(\psi\)-part into the part of `conjCharacter ψ g⁻¹`, that is,
  of \(y\mapsto\psi(g^{-1}yg)\).
- `IsLocallyCharacterOrbit π ψ` says that the translates
  \(\pi(g)(V^{(\psi)})\), \(g\in G\), span \(V\). This is the source's
  condition \(\pi^{(\psi)}=\pi\) for an abelian normal subgroup, except
  that the Lean sum runs over all \(g\in G\) and not over
  representatives of \(G/L\); when \(L\) is abelian each \(\pi(a)\),
  \(a\in L\), preserves \(V^{(\psi)}\) and the two sums agree. This
  comparison is not stated in Lean, and the definition itself assumes
  neither normality nor commutativity of \(L\).

## Coinduction helpers

For a representation \(\tau\) of \(H\): `coind_apply_eval` and
`coind_sub_pow_apply_eval` evaluate \(y\) (and powers of
\(\operatorname{coind}(y)-c\)) at a point \(x\) with
\(xyx^{-1}\in H\) through \(\tau(xyx^{-1})\);
`coind_sub_pow_extendByZero` moves powers of \(\operatorname{coind}(h)-c\)
through the Library's extension by zero `Clifford.extendByZero` (module
`Langlands.Representation.Clifford.Coinduction`), the equivariant
function supported on \(H\) with value \(v\) at \(1\).

## From H to G

- `conjCharacter_of_mem` (`hLZ`): elements of \(H\) fix \(\psi\);
  `le_characterStabilizer` (`hLZ`): \(H\le G_\psi\).
  `conjCharacter_ne_of_not_mem` (`hψ`): elements outside \(H\) move
  \(\psi\). `commute_of_le_centralizer` (`hLH`, `hLZ`): the elements of
  \(L\) commute.
- `extendByZero_mem_characterPart` (`hLH`): the extension by zero of a
  vector of the \(\psi\)-part of \(\tau\) lies in the \(\psi\)-part of
  the coinduction.
- `isLocallyCharacterOrbit_coind` (`hLH`, finite index): if \(\tau\) is
  locally-\(\psi\) on \(L\), the coinduction is locally-\(\psi\). By the
  Library's `Clifford.sum_coind_extendByZero`, every equivariant
  function is a sum of translates of extensions by zero.
- `coind_apply_eq_zero_of_mem_characterPart` (`[L.Normal]`, `hLH`,
  `hψ`, \(\tau\) locally-\(\psi\)): a function in the \(\psi\)-part of
  the coinduction vanishes outside \(H\). Its value at \(x\) lies in the
  part of \(\tau\) for the conjugate `conjCharacter ψ x⁻¹`, which differs
  from \(\psi\) for \(x\notin H\), while \(\tau\) is its own
  \(\psi\)-part.
- `restrictCharacterPartInclusion` (`hLZ`): for a representation
  \(\pi\) of \(G\), the inclusion of `restrictCharacterPart H L hLZ ψ π`
  into the restriction of \(\pi\) to \(H\), as an intertwining map.
- `characterPartCoindEval` (`hLZ`): evaluation at \(1\), an
  intertwining map of representations of \(H\) from
  `restrictCharacterPart` of the coinduction to \(\tau\). It is the
  Library's evaluation at one
  `Langlands.Weil.InductionSemisimplicity.evaluationOne` (module
  `Langlands.Weil.Representation.InductionSemisimplicityProof`), from the
  restriction of the coinduction to \(H\) onto \(\tau\), composed with
  `restrictCharacterPartInclusion`. `characterPartCoindEval_apply`
  records its value.
- `characterPartCoindEquiv` (`[L.Normal]`, `hLH`, `hLZ`, `hψ`, \(\tau\)
  locally-\(\psi\)): evaluation at \(1\) is an isomorphism. It is
  injective by the vanishing outside \(H\), and the extension by zero of
  \(v\) is a preimage of \(v\). `characterPartCoindEquiv_apply` records
  its value. Finite index is not used.

## From G to H

Here `[L.Normal]`, `hLH`, `hLZ` and `hψ` are assumed, and \(\pi\) is a
representation of \(G\) with `hπ : IsLocallyCharacterOrbit π ψ`, except
in the first item, which lists its own hypotheses.

- `outerTranslates H L π ψ` is the span of the translates
  \(\pi(g)(V^{(\psi)})\) with \(g\notin H\).
  `apply_mem_outerTranslates` and `outerTranslates_le_comap` (stable
  under \(H\)) assume none of the hypotheses;
  `outerTranslates_le_iSup_ne` (`[L.Normal]`, `hψ`) places it in the span of the parts
  of the characters different from \(\psi\).
- `isCompl_characterPart_outerTranslates`: \(V^{(\psi)}\) and
  `outerTranslates` are complementary. They are disjoint by
  `iSupIndep_characterPart`, and they span \(V\) by `hπ`, sorting the
  translates by \(g\in H\) or \(g\notin H\).
- `characterPartProjection` is the projection of \(V\) onto
  \(V^{(\psi)}\) along `outerTranslates` (Mathlib's
  `Submodule.projectionOnto`), with
  `characterPartProjection_apply_of_mem`,
  `characterPartProjection_apply_of_not_mem` (it kills
  \(\pi(g)w\) for \(g\notin H\) and \(w\in V^{(\psi)}\)) and
  `characterPartProjection_apply_of_mem_outer`.
  `characterPartProjection_apply_apply`: it commutes with \(H\);
  `characterPartProjectionIntertwining` is the resulting intertwining
  map of representations of \(H\).
- `frobeniusCharacterPart` is the map \(\pi\to\operatorname{coind}
  V^{(\psi)}\), \(v\mapsto(x\mapsto p(\pi(x)v))\), attached by Frobenius
  reciprocity to the projection \(p\); it is the Library's
  `Clifford.coindLift` (module
  `Langlands.Representation.Clifford.Coinduction`).
  `frobeniusCharacterPart_apply` records its values.
- `cosetSumCharacterPart` (finite index) is the linear map
  \(f\mapsto\sum_q\pi(x_q^{-1})f(x_q)\) over the right cosets
  \(q=Hx_q\) of \(H\), with \(x_q\) the chosen representative `q.out`
  (`Cosets H` from the Library module
  `Langlands.Weil.Representation.Induction`);
  `cosetSumCharacterPart_apply` records its values and
  `mem_iff_coset_eq` says \(xx_q^{-1}\in H\) exactly when \(q=Hx\).
- `frobenius_cosetSum` and `cosetSum_frobenius` (finite index): the two
  maps are mutually inverse. In the first, at a point \(x\) only the
  coset \(Hx\) contributes, by `characterPartProjection_apply_of_not_mem`.
  The second is checked on each translate \(\pi(g)w\),
  \(w\in V^{(\psi)}\), where only the coset \(Hg^{-1}\) contributes, and
  these translates span \(V\) by `hπ`.
- `coindCharacterPartEquiv` (finite index): `frobeniusCharacterPart` is
  an isomorphism of \(\pi\) onto the coinduction of the \(\psi\)-part
  of its restriction to \(H\).

## The decomposition (3.3)

- `conjCharacter_out_injective` (`[L.Normal]`, `hLZ`, `hψ`): the
  conjugates of \(\psi\) by the representatives \(x_q\) of distinct
  right cosets are distinct.
- `iSupIndep_translates` (`[L.Normal]`, `hLH`, `hLZ`, `hψ`): for every
  representation \(\pi\) of \(G\), the translates
  \(\pi(x_q^{-1})(V^{(\psi)})\) are independent; they lie in the parts
  of the distinct characters `conjCharacter ψ x_q`. Neither finite index
  nor local \(\psi\)-ness is used.
- `iSup_translates_eq_top` (`hLZ`, `hπ`): they span \(V\).
- `isInternal_translates` (`[L.Normal]`, `hLH`, `hLZ`, `hψ`, `hπ`): the
  vector space \(V\) is the internal direct sum of these subspaces
  (Mathlib's `DirectSum.IsInternal` for a family of submodules). No
  statement about the action of \(H\) on the summands is made.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- §2, printed p. 1044 (PDF p. 4): unnormalized full induction
  \(\operatorname{Ind}_H^G\) and Frobenius reciprocity (2.2b); for an
  abelian group \(A\), locally-\(\chi\) representations and
  \(V^{(\chi)}=\bigcup_{m\ge0}\bigcap_{a\in A}\ker(\pi(a)-\chi(a))^m\).
- §2, printed p. 1045 (PDF p. 5): for an abelian normal subgroup \(A\)
  of \(G\) and the restriction \(\tau\) of \(\pi\) to \(A\),
  \(\pi^{(\chi)}=\sum_{g\in G/A}\pi(g)(\tau^{(\chi)})\), and \(\pi\) is
  locally-\(\chi\) if \(\pi^{(\chi)}=\pi\).
- §3.1, printed p. 1045 (PDF p. 5): \(G\) is an \(\ell\)-group, \(H\) a
  normal subgroup of finite index and \(\Gamma=G/H\).
- Lemma 3.3 and its proof, printed p. 1046 (PDF p. 6): let \(L\) be a
  subgroup of \(Z(H)\) normal in \(G\) and \(\psi\) a character of
  \(L\) with \(G_\psi=H\). Then \(\operatorname{Ind}_H^G\) is an
  equivalence from the locally-\(\psi\) representations of \(H\) to
  those of \(G\), with inverse \(\pi\mapsto(\operatorname{Res}^G_H
  \pi)^{(\psi)}\); for locally-\(\psi\) \(\pi\) and
  \(\tau=\operatorname{Res}^G_H\pi\),
  \(\tau=\bigoplus_{g\in\Gamma}\pi(g)(\tau^{(\psi)})\) (3.3). The last
  part concerns essential square-integrability and formal degrees. The
  proof derives \(\operatorname{Ind}_H^G\tau\) locally-\(\psi\) and
  \((\operatorname{Res}\operatorname{Ind}\tau)^{(\psi)}\simeq\tau\) from
  Mackey's formula (3.1), and calls it easy to see that the map
  \(\pi\to\operatorname{Ind}_H^G\tau^{(\psi)}\) corresponding to the
  projection \(\tau\to\tau^{(\psi)}\) is an isomorphism.

Correspondence and differences:

- The groups carry no topology and the representations no smoothness
  condition; coinduction from \(H\) plays the role of the full induction
  \(\operatorname{Ind}_H^G\). Normality of \(H\) is not assumed, and
  finite index only where stated above.
- \(L\le Z(H)\) is `hLH` together with `hLZ`; \(G_\psi=H\) is `hψ`
  together with `le_characterStabilizer`.
- Local \(\psi\)-ness of representations of \(H\) is `IsLocallyCharacter`
  along the inclusion \(L\to H\); for representations of \(G\) it is
  `IsLocallyCharacterOrbit`, as described above.
- The equivalence of categories is given by its object-level parts: the
  coinduction of a locally-\(\psi\) representation is locally-\(\psi\),
  the \(\psi\)-part of the restriction is locally-\(\psi\), and the two
  isomorphisms `characterPartCoindEquiv` and `coindCharacterPartEquiv`.
  The functors and the naturality of these isomorphisms are not stated.
  The part on essential square-integrability and formal degrees is not
  formalized.
- The decomposition (3.3) is stated for the underlying vector space and
  indexed by right cosets \(Hx_q\), with summands
  \(\pi(x_q^{-1})(V^{(\psi)})\); the elements \(x_q^{-1}\) run over
  representatives of \(G/H\).
- The arguments are derived here. The vanishing outside \(H\) and
  `isCompl_characterPart_outerTranslates` replace the appeal to Mackey's
  formula; the inverse of the Frobenius map is the coset sum, without a
  scalar, where the source describes the inverse up to a scalar through
  the reciprocity (2.2c) for compact induction.
