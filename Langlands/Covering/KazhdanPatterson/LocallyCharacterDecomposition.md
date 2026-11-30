# Decomposition of locally-ψ representations along characters extending ψ

This module formalizes formula (3.10) of Lemma 3.9 (6) of Kaplan, Lapid
and Zou (see Sources), together with the part of (2.3b) that its proof
uses: the spanning statement for an abelian group. All representations
are complex representations of groups without topology, on arbitrary
complex vector spaces; \(\pi\) is a representation of a group \(G\) on
\(V\).

- **(2.3b) for an abelian group** (`iSup_characterPart_eq_top`). Let
  \(L\) and \(B\) be subgroups of \(G\) with
  \(L\le\) `Subgroup.centralizer L` (`hLL`, so \(L\) is commutative)
  and \(L\le\) `Subgroup.centralizer B` (`hLB`), with \(B\cap L\) of
  finite index in \(L\) (`[(B.subgroupOf L).FiniteIndex]`). Let
  \(\theta\colon L\to\mathbb C^\times\) be a character such that
  \(\pi\) is locally-\(\theta\) on \(B\cap L\) with an exponent common
  to all elements (`hπ : LocallyCharacterCompatible L B θ (π.comp
  B.subtype)`). Then \(V\) is spanned by the parts \(V^{(\theta')}\)
  along \(L\) of the characters \(\theta'\) of \(L\) that agree with
  \(\theta\) on \(B\cap L\).
- **(3.10)** (`IsSpecialPair.isLocallyCharacterOrbit_iff`). Let \(A\),
  \(H\), \(N\) be subgroups of \(G\) forming a special pair
  (`h : IsSpecialPair A H N`, module
  `Langlands.Covering.KazhdanPatterson.SpecialPair`), with \(A\)
  central (`hAc : A ≤ center G`), cyclic and finite
  (`[IsCyclic A] [Finite A]`). Let \(M\) be a normal subgroup of \(G\)
  (`[M.Normal]`) with \(M\le N\) (`hMN`) and \(A\le M\) (`hAM`), and
  let \(\chi\colon M\to\mathbb C^\times\) be a character whose
  restriction to \(A\) is injective (`hχ`, \(\chi\) is genuine). Then
  \(\pi\) is locally-\(\chi\) (`IsLocallyCharacterOrbit π χ`) exactly
  when it is locally-\(\psi\) along the inclusion of
  \(Z_M(G)=M\cap Z(G)\), for the restriction \(\psi\) of \(\chi\) to
  \(Z_M(G)\). The normality hypothesis is implied by the others:
  `IsSpecialPair.normal_of_le` proves that \(M\) is normal from `h`,
  `hMN` and `hAM`.

The sum of the parts in (2.3b) is direct: for commutative \(L\) this is
`iSupIndep_characterPart` of the module
`Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction`. This
module does not combine spanning and independence into a single
direct-sum statement.

## Joint eigenspaces of a finite commutative group

- `iSup_iInf_eigenspace_eq_top`: for a finite commutative group
  \(\Gamma\) and a representation \(w\) of \(\Gamma\) on any complex
  vector space, \(V\) is spanned by the joint eigenspaces
  \(\bigcap_{\gamma}\ker(w(\gamma)-\mu(\gamma))\), \(\mu\) running over
  the characters \(\Gamma\to\mathbb C^\times\). A vector \(v\) is
  \(|\Gamma|^{-1}\) times the sum of its character sums, the Library's
  `FiniteGeneralLinear.additiveWeightSum` with
  `FiniteGeneralLinear.sum_additiveWeightSum` and
  `FiniteGeneralLinear.apply_additiveWeightSum` (module
  `Langlands.Representation.FiniteGeneralLinear.FiniteAdditiveWeights`),
  and characters are converted by the Library's
  `FiniteRep.AbelianNormalBrauer.ofAddChar`. The Library's weight-space
  decomposition `FiniteRep.WeightSpaces.isInternal_wt` assumes a
  finite-dimensional space and so does not apply here.
- `pow_apply_eq_of_eqOn`: if two endomorphisms \(f\), \(g\) agree on a
  \(g\)-stable subspace \(E\), so do their powers.

## The abelian case of (2.3b)

Here `hLL` is assumed, and `hLB`, finite index and `hπ` where stated.

- `normal_subgroupOf_of_le_centralizer` (`hLL`): \(B\cap L\) is normal
  in \(L\); `subgroupOfQuotientCommGroup` (`hLL`) is the commutative
  group structure on \(L/(B\cap L)\).
- `iSup_characterPart_eq_top` (`hLL`, `hLB`, finite index, `hπ`): the
  statement above. Let \(d\) be the index of \(B\cap L\) in \(L\), so
  \(l^d\in B\) for every \(l\in L\). The action
  `locallyCharacterAction` of the module
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`
  (Kaplan–Lapid–Zou (3.6)),
  \(\sigma(l)=\theta(l)(\theta(l^d)^{-1}\pi(l^d))^{1/d}\), is a
  representation of \(L\) on \(V\) that is locally-\(\theta\) on all of
  \(L\), commutes with \(\pi(L)\), and agrees with \(\pi\) on
  \(B\cap L\) (`commutingCompatible_locallyCharacterAction`, which uses
  `hLB`). Hence \(w(l)=\pi(l)\sigma(l)^{-1}\) is a representation of
  \(L\) trivial on \(B\cap L\), that is, of the finite commutative
  group \(L/(B\cap L)\), commuting with \(\sigma\). On the joint
  eigenspace \(E_\mu\) of \(w\) for a character \(\mu\) of
  \(L/(B\cap L)\), which \(\sigma\) preserves, \(\pi(l)\) acts as
  \(\mu(l)\sigma(l)\); by `pow_apply_eq_of_eqOn`,
  \((\pi(l)-\theta(l)\mu(l))^m\) agrees on \(E_\mu\) with
  \(\mu(l)^m(\sigma(l)-\theta(l))^m\), so \(E_\mu\) lies in the part of
  the character \(\theta\mu\), which agrees with \(\theta\) on
  \(B\cap L\). The spaces \(E_\mu\) span \(V\) by
  `iSup_iInf_eigenspace_eq_top`.

## Characters of Z_M(G)

- `characterPart_le_characterPart_center`: for a subgroup \(M\) of
  \(G\), a character \(\chi\) of \(M\) and a character \(\psi\) of
  \(M\) agreeing with \(\chi\) on \(M\cap Z(G)\), the part of \(\psi\)
  along \(M\) lies in the part along \(M\cap Z(G)\) of the restriction
  of \(\chi\). No other hypothesis is used.

## The special pair case (3.10)

Here `h`, `hMN` and `hAM` are assumed, and the other hypotheses where
stated.

- `IsSpecialPair.normal_of_le` (`h`, `hMN`, `hAM`): \(M\) is normal in
  \(G\), by `normal_of_commutator_mem_le` (module
  `Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`), since
  every commutator \([g,n]\) with \(n\in M\) lies in \(A\le M\)
  (`IsSpecialPair.commutator_mem_of_le`).
- `IsSpecialPair.isLocallyCharacterOrbit_iff` (all hypotheses of the
  opening statement). Forward direction: \(\pi(g)\) maps
  \(V^{(\chi)}\) into the part of the conjugate character
  `conjCharacter χ g⁻¹` (`map_characterPart_le`), which agrees with
  \(\chi\) on \(M\cap Z(G)\) (`conjCharacter_apply_of_mem_center`), so
  each translate lies in the part along \(M\cap Z(G)\) by
  `characterPart_le_characterPart_center`. This direction uses only the
  normality of \(M\). Backward direction: \(M\) is commutative
  (`IsSpecialPair.le_centralizer_of_injective`, Lemma 3.9 (6)) and
  centralizes \(Z(G)\), and \(M\cap Z(G)\) has finite index in \(M\)
  (`finiteIndex_center_subgroupOf`, Lemma 3.9 (4), which uses `hAc`
  and that \(A\) is finite cyclic, with
  `IsSpecialPair.finiteIndex_centralizer`). So
  `iSup_characterPart_eq_top` with \(L=M\), \(B=Z(G)\) and
  \(\theta=\chi\) spans \(V\) by the parts of the characters \(\theta'\)
  of \(M\) agreeing with \(\chi\) on \(M\cap Z(G)\). Each such
  \(\theta'\) is a conjugate `conjCharacter χ g`
  (`IsSpecialPair.exists_conjCharacter_eq_iff`, Lemma 3.9 (6), which
  uses `hAc` and `hχ`), and then
  \(V^{(\theta')}\subseteq\pi(g^{-1})(V^{(\chi)})\) by
  `apply_mem_characterPart_conj`. The lemmas cited in
  this item without a module are in the modules
  `Langlands.Covering.KazhdanPatterson.SpecialPairDuality`,
  `Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian` and
  `Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction`.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- §2, printed pp. 1044–1045 (PDF pp. 4–5): for an abelian group \(A\)
  and a character \(\chi\), \(V^{(\chi)}=\bigcup_{m\ge0}\bigcap_{a\in
  A}\ker(\pi(a)-\chi(a))^m\), and the sum of these parts over all
  characters is direct.
- §2, printed p. 1045 (PDF p. 5): for an abelian normal subgroup \(A\)
  of \(G\), \(\pi^{(\chi)}=\sum_{g\in G/A}\pi(g)(\tau^{(\chi)})\) for the
  restriction \(\tau\) of \(\pi\) to \(A\), and \(\pi\) is
  locally-\(\chi\) if \(\pi^{(\chi)}=\pi\); \(M_\chi(G)\) is the
  category of locally-\(\chi\) representations. If \(B\) is a finite
  index subgroup of \(A\) normal in \(G\), then for every character
  \(\psi\) of \(B\), (2.3b) \(M_\psi(G)=\bigoplus_\chi M_\chi(G)\), with
  \(\chi\) ranging over the \(G\)-orbits of the characters of \(A\) that
  extend a character in the \(G\)-orbit of \(\psi\). No proof is given.
- §3.3, printed pp. 1049–1050 (PDF pp. 9–10): \(A\) is a finite cyclic
  group, \(\widetilde G\) a central extension of \(G\) by \(A\);
  Definition 3.8 of special pairs; a character is genuine if its
  restriction to \(A\) is faithful.
- Lemma 3.9 (6), printed p. 1050 (PDF p. 10): let \((H,N)\) be a
  special pair and \(N'\) a subgroup of \(N\) containing \(A\) with a
  genuine character \(\chi\). Then \(G_\chi=Z_G(N')\), \(N'\) is
  abelian, the \(G\)-orbit of \(\chi\) consists of the characters of
  \(N'\) extending the restriction \(\psi\) of \(\chi\) to
  \(Z_{N'}(G)\), and (3.10) \(M_\chi(G)=M_\psi(G)\). The proof, printed
  p. 1051 (PDF p. 11), says: "For (3.10) we use (2.3b)."

Correspondence and differences:

- The module writes \(M\) for \(N'\). The groups carry no topology and
  the representations no smoothness condition. The equality of
  categories (3.10) is stated on objects: a representation is
  locally-\(\chi\) exactly when it is locally-\(\psi\). Local
  \(\chi\)-ness for the normal subgroup \(M\) is
  `IsLocallyCharacterOrbit` (translates of \(V^{(\chi)}\) over all
  \(g\in G\)); for the central subgroup \(M\cap Z(G)\) it is
  `IsLocallyCharacter` along the inclusion, where the source's sum over
  \(G\)-conjugates reduces to \(V^{(\psi)}\) because \(\psi\) is
  \(G\)-invariant.
- Of (2.3b), the module states only the case used in the proof of
  (3.10): the spanning statement for a commutative group \(L\) in the
  role of the source's \(A\), with \(B\cap L\) in the role of the
  source's \(B\), and with the characters themselves, not their
  \(G\)-orbits, as index set. Its Lean form takes a representation of
  the ambient group \(G\) and uses only its restriction to \(L\), and it
  assumes local \(\theta\)-ness on \(B\cap L\) for a character
  \(\theta\) of \(L\) instead of local \(\psi\)-ness for a character
  \(\psi\) of the subgroup. Normality of \(B\) in \(G\) is not assumed;
  instead \(L\) centralizes \(B\) (`hLB`). The decomposition of the
  category and the \(G\)-orbit form are not formalized.
- The arguments are derived here: the proof of the abelian case of
  (2.3b) through the action (3.6) of Lemma 3.4 and the joint eigenspaces
  of \(L/(B\cap L)\), and the deduction of (3.10) from it through
  Lemma 3.9 (4) and (6), which expands the source's one-line proof.
