# Transitivity of the well-matched transfer

This module formalizes Corollary 3.21 of Kaplan, Lapid and Zou (see
Sources) on objects: the transfer from \(G_1\) to \(G_3\) is the
transfer from \(G_1\) to \(G_2\) followed by a transfer from \(G_2\) to
\(G_3\) through larger groups \(H_i'\). The statement is an equivalence
of representations for one choice of Lagrangian subgroups and
characters. All groups are abstract groups without topology, and
representations are complex representations on arbitrary vector spaces.

Let \(G_1,G_2,G_3\) be groups. The hypotheses of the main result
`wellMatchedTransferTransEquiv` are:

- special pairs \((H_i,N_i)\) with kernel \(A_i\) in \(G_i\) for
  \(i=1,2,3\) (`h₁ : IsSpecialPair A₁ H₁ N₁`, `h₂`, `h₃`), and special
  pairs \((H_i',N_i')\) with kernel \(A_i\) in \(G_i\) for \(i=2,3\)
  (`h₂' : IsSpecialPair A₂ H₂' N₂'`, `h₃'`), with \(H_i\le H_i'\)
  (`hH₂`, `hH₃`) and \(N_i'\le N_i\) (`hN₂`, `hN₃`);
- a Lagrangian subgroup \(L_1\) of \(N_1\) (`hL₁ : L₁ ≤ N₁`,
  `hLag₁ : IsLagrangian (L₁.subgroupOf N₁)`) and a character
  \(\theta_1\) of \(L_1\) (`θ₁ : L₁ →* ℂˣ`);
- for \(i=2,3\): a Lagrangian subgroup \(P_i\) of \(N_i\cap H_i'\)
  (`hP₂ : P₂ ≤ N₂ ⊓ H₂'`, `hLagP₂ : IsLagrangian (P₂.subgroupOf (N₂ ⊓ H₂'))`,
  and `hP₃`, `hLagP₃`), a Lagrangian subgroup \(L_i\) of \(N_i'\)
  (`hL₂ : L₂ ≤ N₂'`, `hLag₂ : IsLagrangian (L₂.subgroupOf N₂')`, and
  `hL₃`, `hLag₃`), and a character \(\theta_i\) of \(P_iL_i\)
  (`θ₂ : (P₂ ⊔ L₂ : Subgroup G₂) →* ℂˣ`, `θ₃`); write \(\theta_i'\) for
  the restriction of \(\theta_i\) to \(L_i\)
  (`θᵢ.comp (Subgroup.inclusion le_sup_right)`);
- group isomorphisms \(\iota_{12}\colon H_1\to H_2\),
  \(\iota_{23}\colon H_2\to H_3\), \(\iota_{23}'\colon H_2'\to H_3'\)
  and \(\iota_{13}\colon H_1\to H_3\) (`ι₁₂`, `ι₂₃`, `ι₂₃'`, `ι₁₃`)
  such that
  - `hι₁₂`: for \(x\in H_1\), \(x\in N_1\) if and only if
    \(\iota_{12}(x)\in N_2\);
  - `hθ₁₂`: \(\theta_2(\iota_{12}(x))=\theta_1(x)\) for every
    \(x\in H_1\) with \(x\in L_1\) and \(\iota_{12}(x)\in P_2L_2\);
  - `hιι'`: \(\iota_{23}\) is the restriction of \(\iota_{23}'\):
    \(\iota_{23}(x)=\iota_{23}'(x)\) for \(x\in H_2\);
  - `hιP`: for \(x\in H_2'\), \(x\in P_2\) if and only if
    \(\iota_{23}'(x)\in P_3\);
  - `hθιP`: \(\theta_3(\iota_{23}'(x))=\theta_2(x)\) for every
    \(x\in H_2'\) with \(x\in P_2\) and \(\iota_{23}'(x)\in P_3\);
  - `hι'N`: for \(x\in H_2'\), \(x\in N_2'\) if and only if
    \(\iota_{23}'(x)\in N_3'\);
  - `hι₂₃`: for \(x\in H_2\), \(x\in N_2\) if and only if
    \(\iota_{23}(x)\in N_3\);
  - `hι₁₃`: \(\iota_{13}(x)=\iota_{23}(\iota_{12}(x))\) for
    \(x\in H_1\);
- \(A_2\le L_2\) (`hAL₂`), \(\theta_2'\) is injective on \(A_2\)
  (`hθ₂ : Function.Injective ((θ₂.comp (Subgroup.inclusion le_sup_right)).comp (Subgroup.inclusion hAL₂))`),
  and \(A_2\) is central, finite and cyclic
  (`hAc₂ : A₂ ≤ center G₂`, `[IsCyclic A₂]`, `[Finite A₂]`).

No condition on \(A_1\) or \(A_3\) beyond the special pair conditions is
used.

`IsSpecialPair A H N` (module
`Langlands.Covering.KazhdanPatterson.SpecialPair`) says: \(A\le H\),
\(H\) is normal of finite index in \(G\), \(A\le N\), every commutator
\([g,n]\) with \(g\in G\), \(n\in N\) lies in \(A\), \(N\) centralizes
\(H\), and \(Z_G(H\cap N)=NH\). `IsLagrangian L` for a subgroup \(L\)
of a group \(N\) (module
`Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`) is
\(Z_N(L)=L\). Products of subgroups are written as joins `⊔`. A
representation is locally-\(\chi\) on a subgroup \(Z\) if every vector
is killed by a power of all the operators \(\pi(z)-\chi(z)\),
\(z\in Z\), with an exponent common to all \(z\) (`IsLocallyCharacter`,
module `Langlands.Covering.KazhdanPatterson.LocallyCharacterExtension`).

The module `Langlands.Covering.KazhdanPatterson.WellMatchedTransfer`
defines the transfer
\(T\pi=\operatorname{LI}_{\theta}(\operatorname{LR}_{\theta}\pi\circ\iota^{-1})\)
of a representation \(\pi\) (`wellMatchedTransfer`), for special pairs
in two groups, Lagrangian subgroups of their second members, characters
of these and an isomorphism of their first members satisfying its
matching and congruence hypotheses. Here
\(\operatorname{LR}_\theta\) is the Lagrangian restriction and
\(\operatorname{LI}_\theta\) the Lagrangian induction of the module
`Langlands.Covering.KazhdanPatterson.LagrangianInduction`. Three
transfers appear:

- \(T_{12}\pi\), the transfer from \(G_1\) to \(G_2\) through
  \((H_1,N_1)\) and \((H_2,N_2)\) along \(\iota_{12}\), with \(L_1\),
  \(\theta_1\) and the Lagrangian subgroup \(P_2L_2\) of \(N_2\)
  (`seesawLagrangian_le`, `IsSpecialPair.isLagrangian_sup`) with
  \(\theta_2\);
- \(T_{13}\pi\), the transfer from \(G_1\) to \(G_3\) through
  \((H_1,N_1)\) and \((H_3,N_3)\) along \(\iota_{13}\), with \(L_1\),
  \(\theta_1\) and \(P_3L_3\), \(\theta_3\);
- \(T_{23}'\sigma\), the transfer of a representation \(\sigma\) of
  \(G_2\) to \(G_3\) through \((H_2',N_2')\) and \((H_3',N_3')\) along
  \(\iota_{23}'\), with \(L_2\), \(\theta_2'\) and \(L_3\),
  \(\theta_3'\).

## Results

- `mem_iff_of_comp` (`hι₁₂`, `hι₂₃`, `hι₁₃`): for \(x\in H_1\),
  \(x\in N_1\) if and only if \(\iota_{13}(x)\in N_3\). After rewriting
  \(\iota_{13}(x)=\iota_{23}(\iota_{12}(x))\), this chains `hι₁₂` and
  `hι₂₃`. It is the matching hypothesis of \(T_{13}\).
- `character_eq_of_comp` (`h₂`, `h₂'`, `hH₂`, `hN₂`, `hL₁`, `hP₂`,
  `hLagP₂`, `hL₂`, `hLag₂`, `hι₁₂`, `hθ₁₂`, `hιι'`, `hιP`, `hθιP`,
  `hι₁₃`): \(\theta_3(\iota_{13}(x))=\theta_1(x)\) for every
  \(x\in H_1\) with \(x\in L_1\) and \(\iota_{13}(x)\in P_3L_3\); it is
  the congruence hypothesis of \(T_{13}\). The hypothesis `hι₁₃` makes
  \(\iota_{13}\) equal to the composite `ι₁₂.trans ι₂₃`
  (`MulEquiv.ext`). The Library's `trans_character_eq` (module
  `Langlands.Covering.KazhdanPatterson.WellMatchedTransferComposition`)
  then applies with the Lagrangian subgroup \(P_2L_2\) of \(N_2\) and
  the congruence `congruous_sup` of \(\theta_2\) and \(\theta_3\) under
  \(\iota_{23}\) (module
  `Langlands.Covering.KazhdanPatterson.WellMatchedTransferPairIndependence`).
- `injective_comp_inclusion_sup_right` (`hθ₂`): \(\theta_2\) is
  injective on \(A_2\), viewed as a subgroup of \(P_2L_2\) through
  \(A_2\le L_2\le P_2L_2\); this is `hθ₂`, since \(\theta_2'\) is the
  restriction of \(\theta_2\).
- `wellMatchedTransferTransEquiv` (all hypotheses above): for every
  representation \(\pi\) of \(G_1\), an equivalence of representations
  of \(G_3\)
  \[
  T_{13}\pi\;\simeq\;T_{23}'(T_{12}\pi),
  \]
  stated as `(wellMatchedTransfer h₁ h₃ … θ₁ … θ₃ ι₁₃ … π).Equiv
  (wellMatchedTransfer h₂' h₃' hL₂ hLag₂ θ₂' hL₃ hLag₃ θ₃' ι₂₃' hι'N …
  (wellMatchedTransfer h₁ h₂ … θ₁ … θ₂ ι₁₂ hι₁₂ hθ₁₂ π))`, with the
  matching and congruence arguments supplied by `mem_iff_of_comp`,
  `character_eq_of_comp` and `congruous_sup_right` (module
  `Langlands.Covering.KazhdanPatterson.WellMatchedTransferPairIndependence`).

## Proof of the main result

The proof first replaces \(\iota_{13}\) by the composite
\(\iota_{23}\circ\iota_{12}\) (`hι₁₃` and `MulEquiv.ext`). Write
\(T_{23}\) for the transfer from \(G_2\) to \(G_3\) through
\((H_2,N_2)\) and \((H_3,N_3)\) along \(\iota_{23}\), with \(P_2L_2\),
\(\theta_2\) and \(P_3L_3\), \(\theta_3\); its congruence hypothesis is
`congruous_sup`. Then:

1. \(T_{13}\pi\simeq T_{23}(T_{12}\pi)\): the inverse of the Library's
   `wellMatchedTransferCompEquiv` (module
   `Langlands.Covering.KazhdanPatterson.WellMatchedTransferComposition`).
   It needs \(A_2\le P_2L_2\) (from `hAL₂`) and the injectivity of
   \(\theta_2\) on \(A_2\) (`injective_comp_inclusion_sup_right`).
2. \(T_{23}(T_{12}\pi)\simeq T_{23}'(T_{12}\pi)\): the inverse of
   `wellMatchedTransferPairEquiv` (module
   `Langlands.Covering.KazhdanPatterson.WellMatchedTransferPairIndependence`,
   Lemma 3.20 of the source) for the groups \(G_2\), \(G_3\), with the
   special pairs \((H_i,N_i)\), \((H_i',N_i')\), the subgroups \(P_i\),
   \(L_i\), the characters \(\theta_i\) and the isomorphisms
   \(\iota_{23}'\), \(\iota_{23}\). It needs `hAL₂`, `hθ₂`, `hAc₂`,
   `[IsCyclic A₂]`, `[Finite A₂]`, and that \(T_{12}\pi\) is
   locally-\(\chi_2\) on \(Z_{N_2}(G_2)=N_2\cap Z(G_2)\) for the
   restriction \(\chi_2\) of \(\theta_2\). The last condition is the
   Library's `isLocallyCharacter_wellMatchedTransfer` (module
   `Langlands.Covering.KazhdanPatterson.WellMatchedTransfer`), which
   uses \(A_2\le P_2L_2\), the injectivity of \(\theta_2\) on \(A_2\)
   and `hAc₂`, `[IsCyclic A₂]`, `[Finite A₂]`.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- Corollary 3.21, printed p. 1060 (PDF p. 20): "Let
  \(p_i\colon G_i\to\underline G\), where \(i=1,2,3\) be three
  \(A\)-coverings of \(\underline G\). Let \(\underline H\le\underline H'\)
  and \(\underline N'\le\underline N\) be four subgroups of
  \(\underline G\). Let \(H_i,H'_i,N_i,N'_i\) be the inverse images of
  \(\underline H,\underline H',\underline N,\underline N'\) under
  \(p_i\) in \(G_i\), for \(i=1,2,3\). Assume that (1) For
  \(1\le i<j\le 3\), \((H_i,N_i)\) and \((H_j,N_j)\) are well-matched
  special pairs for \(G_i\) and \(G_j\). (2) \((H_2',N'_2)\) and
  \((H_3',N_3')\) are well-matched special pairs for \(G_2\) and
  \(G_3\). (3) \(\iota_{H_1}^{H_3}=\iota_{H_2}^{H_3}\circ\iota_{H_1}^{H_2}\).
  (4) \(\iota_{H_2}^{H_3}\) is the restriction of
  \(\iota_{H_2'}^{H_3'}\). (5) \(Z_{N_i\cap H_i'}(G_i)\le H_i\), for
  \(i=2,3\). Let \(\chi_i\) be a genuine character of \(Z_{N_i}(G)\),
  for \(i=1,2,3\) such that \(\chi_i\) and \(\chi_j\) are compatible for
  \(i<j\). Let \(\chi'_i\) be the restriction of \(\chi_i\) to
  \(Z_{N_i'}(G)\), for \(i=2,3\). Then,
  \(\mathfrak F_{G_1,H_1,\chi_1}^{G_3,H_3,\chi_3}=
  \mathfrak F_{G_2,H_2',\chi'_2}^{G_3,H_3',\chi'_3}|_{\mathcal M_{\chi_2}(G_2)}\circ
  \mathfrak F_{G_1,H_1,\chi_1}^{G_2,H_2,\chi_2}\)."
- Proof of Corollary 3.21, printed p. 1060 (PDF p. 20): "Indeed, by
  Lemma 3.20, it is enough to check that
  \(\mathfrak F_{G_1,H_1,\chi_1}^{G_3,H_3,\chi_3}=
  \mathfrak F_{G_2,H_2,\chi_2}^{G_3,H_3,\chi_3}\circ
  \mathfrak F_{G_1,H_1,\chi_1}^{G_2,H_2,\chi_2}\). This is immediate
  from Definition (3.20)." The two steps of the proof above are these
  two reductions, in the opposite order.
- Lemma 3.20, printed p. 1059 (PDF p. 19), and the definition (3.20) of
  the transfer in the proof of Proposition 3.19, printed p. 1059 (PDF
  p. 19): the ingredients of steps 2 and 1.

Correspondence and differences:

- The roles of \((H_i,N_i)\), \((H_i',N_i')\) and of \(\iota_{12}\),
  \(\iota_{23}\), \(\iota_{23}'\), \(\iota_{13}\) (the source's
  \(\iota_{H_1}^{H_2}\), \(\iota_{H_2}^{H_3}\), \(\iota_{H_2'}^{H_3'}\),
  \(\iota_{H_1}^{H_3}\)) are those of the source; `hι₁₃` is hypothesis
  (3) and `hιι'` hypothesis (4). The source's transfers are functors
  defined by choosing congruous characters and, through Proposition
  3.10, Lagrangian subgroups and characters; here the Lagrangian
  subgroups \(L_1\), \(P_iL_i\), \(L_i\) and the characters
  \(\theta_1\), \(\theta_i\), \(\theta_i'\) are given. The source's
  \(\chi_1\) and \(\chi_i\) (\(i=2,3\)) are the restrictions of
  \(\theta_1\) and \(\theta_i\) to \(Z_{N_1}(G_1)\) and
  \(Z_{N_i}(G_i)\), and its \(\chi_i'\) the restrictions of
  \(\theta_i'\) to \(Z_{N_i'}(G_i)\), which are the restrictions of
  \(\chi_i\), as in the source. The Lean statement assumes the matching
  `hιP`, `hθιP` of the chosen \(P_i\) and \(\theta_i|_{P_i}\) under
  \(\iota_{23}'\) and the congruence `hθ₁₂`; it does not prove that such
  choices exist for given compatible \(\chi_i\).
- Under these hypotheses the congruences needed by the transfers
  \(T_{13}\) and \(T_{23}'\) are derived (`character_eq_of_comp`,
  `congruous_sup_right`), as is the matching of \(N_1\) and \(N_3\)
  under \(\iota_{13}\) (`mem_iff_of_comp`). Hypothesis (5) of the source
  is not used.
- The source's well-matched pairs come with conditions over a common
  base group \(\underline G\); here only the elementwise matchings
  `hι₁₂`, `hι₂₃`, `hι'N` used by `wellMatchedTransfer` are assumed.
  Genuineness of \(\chi_2\) is replaced by its algebraic consequence
  used here, the injectivity of \(\theta_2'\) on \(A_2\), together with
  \(A_2\le L_2\); genuineness of \(\chi_1\) and \(\chi_3\) is not
  used.
- The source states the identity on \(\mathcal M_{\chi_1}(G_1)\), the
  representations of \(G_1\) that are locally-\(\chi_1\) on
  \(Z_{N_1}(G_1)\). The Lean result holds for every representation
  \(\pi\) of \(G_1\): neither step uses a condition on \(\pi\), since
  \(T_{12}\pi\) is locally-\(\chi_2\) for every \(\pi\). It is an
  equivalence of representations for each \(\pi\), for the chosen
  Lagrangian subgroups and characters. The equality of functors of the
  source, their naturality and their independence of the choices are
  not formalized here.
- The groups carry no topology and the representations no smoothness
  condition. Induction is coinduction from subgroups of finite index.
