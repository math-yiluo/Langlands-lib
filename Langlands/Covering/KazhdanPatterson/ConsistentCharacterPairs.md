# Consistent pairs of characters

This module formalizes Lemma 3.13 of Kaplan, Lapid and Zou (see
Sources) and the statements of Lemma 3.14 (5) of the source on
characters. Let \(G\) be a group and \(A_2\le A_1\), \(B_2\le B_1\) and
\(D\) subgroups of \(G\) such that every element of \(A_1\) commutes
with every element of \(B_1\) and \(A_1B_2=A_2B_1=D\), and let
\(\psi_2\), \(\chi_2\) be consistent characters of \(A_2\) and \(B_2\).
Then the consistent pairs \((\psi_1,\chi_1)\) of an extension of
\(\psi_2\) to \(A_1\) and an extension of \(\chi_2\) to \(B_1\) are in
bijection with the extensions to \(D\) of the character \(\psi_2\chi_2\)
of \(A_2B_2\) (part (1)); if moreover \(A_1\cap B_2=A_2\cap B_1\), they
form the graph of a bijection between the extensions of \(\psi_2\) and
those of \(\chi_2\) (part (2)). For special pairs \((H,N_1)\),
\((H,N_2)\) with \(N_2\le N_1\) and a central, finite, cyclic kernel
\(A\), both parts apply to \(A_i=N_i\cap H\), \(B_i=N_i\cap Z(G)\) and
\(D=Z(N_1)\). All groups are abstract groups without topology, and a
character of a subgroup \(K\) is any group homomorphism
\(K\to\mathbb C^\times\) (`K →* ℂˣ`), with no continuity condition.
These are algebraic generalizations of the source's statements, which
concern an abelian \(\ell\)-group \(D\) and locally constant characters.

Products of subgroups are written as joins `⊔`; the product \(AB\) of
subgroups whose elements commute is a subgroup, equal to \(A\sqcup B\).
\(Z(G)\) is `center G`, and the centre \(Z(N)\) of a subgroup \(N\),
viewed in \(G\), is `(center N).map N.subtype`.

## Definitions

- `CharactersConsistent ψ χ`, for characters
  \(\psi\colon A\to\mathbb C^\times\) and \(\chi\colon B\to\mathbb
  C^\times\) of subgroups \(A\), \(B\) of \(G\): \(\psi\) and \(\chi\)
  agree on \(A\cap B\) (§3.4 of the source).
  `charactersConsistent_iff` restates it elementwise.
- `supCharacter hAB ψ χ hψχ`, for subgroups with
  `hAB : A ≤ centralizer B` (every element of \(A\) commutes with every
  element of \(B\)) and consistent characters
  (`hψχ : CharactersConsistent ψ χ`): the character \(\psi\chi\) of
  \(AB=A\sqcup B\) with \((\psi\chi)(ab)=\psi(a)\chi(b)\)
  (`supCharacter_apply_commutingProductHom`). The source notes after
  the definition of consistency that this character is well defined and
  extends both characters.
- `characterExtensions hK ψ`, for subgroups `hK : K ≤ K'` and a
  character \(\psi\) of \(K\): the set of characters \(\psi'\) of
  \(K'\) whose restriction to \(K\) is \(\psi\)
  (`ψ'.comp (Subgroup.inclusion hK) = ψ`).
  `mem_characterExtensions_iff` restates membership elementwise.

The Library's `commutingProductHom A B hAB : A × B →* ↥(A ⊔ B)` (module
`Langlands.Covering.KazhdanPatterson.CentralCharacterExtension`) is the
multiplication map \((a,b)\mapsto ab\), and
`commutingProductHom_surjective` says that it is surjective. The
character `supCharacter` is Mathlib's `MonoidHom.liftOfSurjective` of
the character `ψ.coprod χ`, \((a,b)\mapsto\psi(a)\chi(b)\), of
\(A\times B\) along this map. The kernel condition holds because
\(ab=1\) gives \(a=b^{-1}\in A\cap B\), so
\(\psi(a)\chi(b)=\chi(a)\chi(b)=\chi(ab)=1\) by consistency. The
analogous construction for a representation of one subgroup and a
character of the other is the Library's `centralCharacterExtension` in
the same module.

## Results on the product character

For subgroups \(A\), \(B\) with `hAB` and consistent characters
\(\psi\), \(\chi\) (`hψχ`):

- `supCharacter_apply_of_mem_left`, `supCharacter_apply_of_mem_right`:
  \(\psi\chi\) takes the value \(\psi(x)\) at \(x\in A\) and
  \(\chi(x)\) at \(x\in B\) (write \(x=x\cdot1\), respectively
  \(1\cdot x\)).
- `supCharacter_comp_inclusion_left`,
  `supCharacter_comp_inclusion_right`: \(\psi\chi\) extends \(\psi\)
  and \(\chi\).
- `sup_character_ext` (`hAB` only): two characters of \(AB\) that agree
  on \(A\) and on \(B\) are equal, since every element is a product
  \(ab\).

## Lemma 3.13

The hypotheses are:

- subgroups \(A_1,A_2,B_1,B_2,D\) of \(G\) with \(A_2\le A_1\)
  (`hA`) and \(B_2\le B_1\) (`hB`);
- every element of \(A_1\) commutes with every element of \(B_1\)
  (`hAB : A₁ ≤ centralizer B₁`);
- \(A_1B_2=D\) (`hD₁ : A₁ ⊔ B₂ = D`) and \(A_2B_1=D\)
  (`hD₂ : A₂ ⊔ B₁ = D`);
- \(A_1\cap B_2=A_2\cap B_1\) (`hI : A₁ ⊓ B₂ = A₂ ⊓ B₁`);
- characters \(\psi_2\) of \(A_2\) and \(\chi_2\) of \(B_2\) that are
  consistent (`hψχ₂ : CharactersConsistent ψ₂ χ₂`).

Write \(X\) for `characterExtensions hA ψ₂` (the extensions of
\(\psi_2\) to \(A_1\)), \(Y\) for `characterExtensions hB χ₂` (the
extensions of \(\chi_2\) to \(B_1\)), and \(Z\) for the subtype of
\(X\times Y\) of pairs with `CharactersConsistent p.1.1 p.2.1`.

Auxiliary results, each with the hypotheses listed:

- `le_centralizer_of_le_right` (`hB`, `hAB`): \(A_1\) commutes with
  \(B_2\); `le_centralizer_of_le_left` (`hA`, `hAB`): \(A_2\) commutes
  with \(B_1\).
- `right_le_sup_left_right` (`hD₁`, `hD₂`): \(B_1\le A_1B_2\);
  `left_le_sup_left_right` (`hD₁`, `hD₂`): \(A_1\le A_2B_1\).
- `sup_le_of_sup_eq` (`hB`, `hD₂`): \(A_2B_2\le D\);
  `le_sup_of_sup_eq` (`hB`, `hD₁`): \(D\le A_1B_1\).
- `charactersConsistent_of_mem_left` (`hA`, `hI`, `hψχ₂`): every
  extension \(\psi_1\) of \(\psi_2\) to \(A_1\) is consistent with
  \(\chi_2\), because \(A_1\cap B_2=A_2\cap B_1\le A_2\);
  `charactersConsistent_of_mem_right` (`hB`, `hI`, `hψχ₂`): every
  extension \(\chi_1\) of \(\chi_2\) to \(B_1\) is consistent with
  \(\psi_2\), because \(A_2\cap B_1=A_1\cap B_2\le B_2\).

Main constructions and results (all hypotheses above, except where
noted):

- `consistentPartnerRight`: \(X\to Y\), sending \(\psi_1\) to the
  restriction to \(B_1\le A_1B_2=D\) of the character \(\psi_1\chi_2\)
  of \(A_1B_2\). It extends \(\chi_2\) by
  `supCharacter_apply_of_mem_right`. `consistentPartnerLeft`: \(Y\to
  X\), sending \(\chi_1\) to the restriction to \(A_1\le A_2B_1=D\) of
  \(\psi_2\chi_1\). The lemmas `consistentPartnerRight_apply` and
  `consistentPartnerLeft_apply` unfold them.
- `charactersConsistent_iff_consistentPartnerRight_eq`: for
  \(\psi_1\in X\) and \(\chi_1\in Y\), \(\psi_1\) and \(\chi_1\) are
  consistent if and only if \(\chi_1\) is
  `consistentPartnerRight ψ₁`. If they are consistent and \(b\in B_1\),
  write \(b=ab_2\) with \(a\in A_1\), \(b_2\in B_2\) (surjectivity of
  `commutingProductHom` on \(A_1B_2\)); then \(a=bb_2^{-1}\in A_1\cap
  B_1\), and the partner takes the value
  \(\psi_1(a)\chi_2(b_2)=\chi_1(a)\chi_1(b_2)=\chi_1(b)\). Conversely,
  the partner agrees with \(\psi_1\) on \(A_1\cap B_1\) by
  `supCharacter_apply_of_mem_left`.
  `charactersConsistent_iff_consistentPartnerLeft_eq` is the symmetric
  statement for `consistentPartnerLeft`.
- `consistentPartnerEquiv : X ≃ Y`, part (2): `consistentPartnerRight`
  with inverse `consistentPartnerLeft`. Since \(\psi_1\) is consistent
  with its partner, the previous result for `consistentPartnerLeft`
  gives that the partner of the partner of \(\psi_1\) is \(\psi_1\),
  and symmetrically.
  `charactersConsistent_iff_consistentPartnerEquiv`: \((\psi_1,\chi_1)\in
  X\times Y\) is consistent if and only if
  `consistentPartnerEquiv ψ₁ = χ₁`; that is, \(Z\) is the graph of
  `consistentPartnerEquiv`.
- `consistentPairsEquiv`, part (1), with hypotheses `hA`, `hB`, `hAB`,
  `hD₁`, `hD₂`, `hψχ₂` (the hypothesis `hI` is not needed): a bijection
  from \(Z\) to `characterExtensions (sup_le_of_sup_eq hB hD₂)
  (supCharacter _ ψ₂ χ₂ hψχ₂)`, the set of extensions to \(D\) of the
  character \(\psi_2\chi_2\) of \(A_2B_2\). A consistent pair
  \((\psi_1,\chi_1)\) goes to the restriction to \(D\le A_1B_1\) of
  \(\psi_1\chi_1\); it extends \(\psi_2\chi_2\) by `sup_character_ext`,
  since it agrees with \(\psi_2\) on \(A_2\) and with \(\chi_2\) on
  \(B_2\). A character \(\theta\) of \(D\) extending \(\psi_2\chi_2\)
  goes to its restrictions to \(A_1\le D\) and \(B_1\le D\), which
  extend \(\psi_2\) and \(\chi_2\) and are consistent, being
  restrictions of one character. The two maps are inverse: the
  restriction of \(\psi_1\chi_1\) to \(A_1\) is \(\psi_1\) (and to
  \(B_1\) is \(\chi_1\)), and for \(x=ab\in D\) with \(a\in A_1\),
  \(b\in B_1\), \(\theta(a)\theta(b)=\theta(x)\).

## Lemma 3.14 (5)

Here \(A\), \(H\), \(N_1\), \(N_2\) are subgroups of \(G\) with special
pairs `h₁ : IsSpecialPair A H N₁` and `h₂ : IsSpecialPair A H N₂`
(module `Langlands.Covering.KazhdanPatterson.SpecialPair`),
\(N_2\le N_1\) (`hN`), \(A\) central (`hAc : A ≤ center G`), finite and
cyclic (`[IsCyclic A]`, `[Finite A]`), and \(\psi_2\), \(\chi_2\)
consistent characters of \(N_2\cap H\) (`H ⊓ N₂`) and
\(N_2\cap Z(G)\) (`N₂ ⊓ center G`) (`hψχ₂`). `IsSpecialPair A H N` says:
\(A\le H\), \(H\) is normal of finite index in \(G\), \(A\le N\), every
commutator \([g,n]\) with \(g\in G\), \(n\in N\) lies in \(A\), \(N\)
centralizes \(H\), and \(Z_G(H\cap N)=NH\).

Lemma 3.13 is applied with \(A_i=N_i\cap H\), \(B_i=N_i\cap Z(G)\) and
\(D=Z(N_1)\):

- `le_centralizer_inf_center` (no hypotheses): every element of a
  subgroup \(K\) commutes with every element of \(K'\cap Z(G)\); this
  gives `hAB`.
- `inf_inf_center_eq_of_le` (`hN`):
  \((N_1\cap H)\cap(N_2\cap Z(G))=(N_2\cap H)\cap(N_1\cap Z(G))\),
  both being \(N_2\cap H\cap Z(G)\); this gives `hI`.
- `sup_inf_center_eq_center_of_le` (`h₁`, `h₂`, `hN`, `hAc`,
  `[IsCyclic A]`, `[Finite A]`): \((N_1\cap H)(N_2\cap Z(G))=Z(N_1)\),
  the Library's `IsSpecialPair.center_eq_sup_inf_of_le` (Lemma 3.14 (2),
  first equality; module
  `Langlands.Covering.KazhdanPatterson.SpecialPairCompatibility`) with
  the factors exchanged; this gives `hD₁`.
- `inf_sup_inf_center_eq_center_of_le` (same hypotheses):
  \((N_2\cap H)(N_1\cap Z(G))=Z(N_1)\), the Library's
  `IsSpecialPair.center_eq_inf_sup_of_le` (Lemma 3.14 (2), second
  equality) with the factors exchanged; this gives `hD₂`.

With all the hypotheses of this section:

- `specialPairPartnerEquiv`: `consistentPartnerEquiv` for these
  subgroups, a bijection from the extensions of \(\psi_2\) to
  \(N_1\cap H\) to the extensions of \(\chi_2\) to \(N_1\cap Z(G)\).
- `charactersConsistent_iff_specialPairPartnerEquiv`: an extension
  \(\psi_1\) of \(\psi_2\) and an extension \(\chi_1\) of \(\chi_2\) are
  consistent if and only if `specialPairPartnerEquiv ψ₁ = χ₁`; that is,
  the set of consistent pairs is the graph of this bijection.
- `specialPairConsistentPairsEquiv`: `consistentPairsEquiv` for these
  subgroups, a bijection from the consistent pairs \((\psi_1,\chi_1)\)
  to the extensions to \(Z(N_1)\) of the character \(\psi_2\chi_2\) of
  \((N_2\cap H)(N_2\cap Z(G))\).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- §2, printed p. 1044 (PDF p. 4): "by a character of an \(\ell\)-group
  we always mean a locally constant homomorphism to
  \(\mathbb C^\times\)".
- §3.4, printed p. 1051 (PDF p. 11): "Given two subgroups \(H_1\),
  \(H_2\) of \(G\), we say that characters \(\chi_i\) of \(H_i\), for
  \(i=1,2\) are consistent if they agree on the intersection
  \(H_1\cap H_2\). In the case where \(H_1\) commutes with \(H_2\),
  this condition implies that the character \(\chi_1\chi_2\) of the
  group \(H_1H_2\) is well defined (and extends both \(\chi_i\))."
- §3.5, printed p. 1055 (PDF p. 15): "Lemma 3.13 is elementary." Lemma
  3.13: "Let \(D\) be an abelian \(\ell\)-group. Let
  \(A_1,A_2,B_1,B_2\) be subgroups of \(D\) such that \(A_2\le A_1\),
  \(B_2\le B_1\), \(D=A_1B_2=A_2B_1\), \(A_1\cap B_2=A_2\cap
  B_1(=A_2\cap B_2)\). Let \(\psi_2\) and \(\chi_2\) be consistent
  characters of \(A_2\) and \(B_2\). Denote by \(X\) (resp., \(Y\)) the
  set of extensions of \(\psi_2\) (resp., \(\chi_2\)) to a character of
  \(A_1\) (resp., \(B_1\)). Let \(Z\) be the set of pairs
  \((\psi_1,\chi_1)\in X\times Y\) of consistent characters. Then, (1)
  The set \(Z\) is in bijection with the set of extensions of
  \(\chi_2\psi_2\) to a character of \(D\). (2) The set \(Z\) is the
  graph of a bijection between \(X\) and \(Y\)."
- Lemma 3.14 (5), printed p. 1055 (PDF p. 15): "Let \(\psi_2\) and
  \(\chi_2\) be consistent genuine characters of \(N_2\cap H\) and
  \(N_2\cap Z(G)\). Denote by \(X\) (resp., \(Y\)) the set of extensions
  of \(\psi_2\) (resp., \(\chi_2\)) to a character of \(N_1\cap H\)
  (resp., \(N_1\cap Z(G)\)). Then, the set \(Z\) of pairs
  \((\psi_1,\chi_1)\in X\times Y\) of consistent characters (which is
  in bijection with the set of extensions of \(\chi_2\psi_2\) to a
  character of \(Z(N_1)\)) is the graph of a bijection between \(X\)
  and \(Y\)." The lemma continues with the decompositions
  \(\mathcal M_{\psi_2}(H)=\bigoplus_{\psi_1\in X}\mathcal
  M_{\psi_1}(H)\), \(\mathcal M_{\chi_2}(G)=\bigoplus_{\chi_1\in
  Y}\mathcal M_{\chi_1}(G)\) and the corresponding decomposition of
  the Lagrangian induction \(\operatorname{LI}^{G,\chi_2}_{H,\psi_2,N_2}\)
  as \(\bigoplus_{(\psi_1,\chi_1)\in Z}
  \operatorname{LI}^{G,\chi_1}_{H,\psi_1,N_1}\).
- Proof of Lemma 3.14, printed p. 1056 (PDF p. 16): "Part 5 follows
  from Lemma 3.13 together with parts 2 and 4."

Correspondence and differences:

- The source gives no proof of Lemma 3.13; the proofs above are
  derived. The application in Lemma 3.14 (5) follows the source's
  indication: part (2) of Lemma 3.14 gives \(D=A_1B_2=A_2B_1\) for
  \(D=Z(N_1)\). The identity \(A_1\cap B_2=A_2\cap B_1\) for these
  subgroups (`inf_inf_center_eq_of_le`), which the source does not
  mention, follows from \(N_2\le N_1\).
- In the source \(D\) is an abelian \(\ell\)-group containing the four
  subgroups and the characters are locally constant. Here \(D\) is a
  subgroup of an arbitrary group \(G\), need not be abelian, and only
  the elements of \(A_1\) and \(B_1\) are required to commute (`hAB`);
  \(A_i,B_i\le D\) follows from `hD₁`, `hD₂`. Characters are all
  homomorphisms to \(\mathbb C^\times\); the module does not consider
  topologies, so whether the bijections preserve local constancy is not
  addressed. Part (1) is proved without the hypothesis
  \(A_1\cap B_2=A_2\cap B_1\). The parenthetical
  \(A_1\cap B_2=A_2\cap B_2\) of the source is not used. The source's
  \(\chi_2\psi_2\) is the character `supCharacter _ ψ₂ χ₂ hψχ₂`; the
  order of the factors is immaterial because they commute.
- For Lemma 3.14 (5), the first statement and the parenthetical
  bijection with the extensions to \(Z(N_1)\) are formalized
  (`specialPairPartnerEquiv`,
  `charactersConsistent_iff_specialPairPartnerEquiv`,
  `specialPairConsistentPairsEquiv`). The source's genuine characters
  are here arbitrary characters; genuineness is not used. The
  hypotheses that \(A\) is central, finite and cyclic enter only
  through Lemma 3.14 (2) (the Library results named above), as in the
  source's \(A\)-coverings. The decompositions of
  \(\mathcal M_{\psi_2}(H)\) and \(\mathcal M_{\chi_2}(G)\) and of the
  Lagrangian induction in Lemma 3.14 (5) are not formalized in this
  module.
