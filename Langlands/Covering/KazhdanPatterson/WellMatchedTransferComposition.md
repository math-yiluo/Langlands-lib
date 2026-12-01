# Composition of well-matched transfers

This module shows that the transfer `wellMatchedTransfer` (module `WellMatchedTransfer`) is compatible with composition of the isomorphisms that match the special pairs. All representations are complex representations of groups without topology, on arbitrary complex vector spaces.

For \(i=1,2,3\) let \(G_i\) be a group with subgroups \(A_i,H_i,N_i\) forming a special pair (`h₁`, `h₂`, `h₃ : IsSpecialPair A_i H_i N_i`, module `SpecialPair`). Let \(L_i\le N_i\) be Lagrangian in \(N_i\) (`hL_i`, `hLag_i`) with a character \(\theta_i\colon L_i\to\mathbb C^\times\). Let \(\iota_{12}\colon H_1\to H_2\) and \(\iota_{23}\colon H_2\to H_3\) be group isomorphisms with the hypotheses of `wellMatchedTransfer`:

- `hι₁₂`, `hι₂₃`: \(x\in N_1\) if and only if \(\iota_{12}(x)\in N_2\), and \(y\in N_2\) if and only if \(\iota_{23}(y)\in N_3\);
- `hθ₁₂`, `hθ₂₃`: \(\theta_2(\iota_{12}x)=\theta_1(x)\) whenever \(x\in L_1\) and \(\iota_{12}x\in L_2\), and \(\theta_3(\iota_{23}y)=\theta_2(y)\) whenever \(y\in L_2\) and \(\iota_{23}y\in L_3\).

## Results

- `trans_mem_iff`: the composite \(\iota_{13}=\iota_{23}\circ\iota_{12}\) (`ι₁₂.trans ι₂₃`) matches \(N_1\) and \(N_3\). This chains `hι₁₂` and `hι₂₃`.
- `trans_character_eq`: the composite matches \(\theta_1\) and \(\theta_3\). Let \(x\in H_1\cap L_1\) with \(\iota_{13}x\in L_3\). Since \(L_1\le N_1\), `hι₁₂` puts \(\iota_{12}x\) in \(H_2\cap N_2\). That intersection lies in \(L_2\) (`IsSpecialPair.inf_le_of_isLagrangian`, module `LagrangianInduction`). So `hθ₁₂` and `hθ₂₃` both apply, and they give \(\theta_3(\iota_{13}x)=\theta_2(\iota_{12}x)=\theta_1(x)\).
- `wellMatchedTransferCompEquiv` (also `hAL₂`: \(A_2\le L_2\), and `hθ₂`: \(\theta_2\) is injective on \(A_2\)): for every representation \(\pi\) of \(G_1\), the transfer to \(G_3\) along \(\iota_{23}\) of the transfer of \(\pi\) to \(G_2\) along \(\iota_{12}\) is isomorphic to the transfer of \(\pi\) to \(G_3\) along \(\iota_{13}\). The transfer is \(T\pi=\operatorname{LI}_{\theta}(\operatorname{LR}_{\theta}\pi\circ\iota^{-1})\). By `lagrangianRestrictionWellMatchedTransferEquiv`, which uses `hAL₂` and `hθ₂`, the \(\theta_2\)-Lagrangian restriction of the first transfer is isomorphic to \(\operatorname{LR}_{\theta_1}\pi\circ\iota_{12}^{-1}\). Composing with \(\iota_{23}^{-1}\) gives \(\operatorname{LR}_{\theta_1}\pi\circ\iota_{13}^{-1}\), and `lagrangianInductionEquivOfEquiv` (module `LagrangianCharacterIndependence`) induces the isomorphism.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, §3. The transfer \(F^{G_2,H_2,\chi_2}_{G_1,H_1,\chi_1}\) is defined in (3.20), printed p. 1059 (PDF p. 19). In the proof of Corollary 3.21, printed p. 1060 (PDF p. 20), KLZ reduce to the identity \(F^{G_3,H_3,\chi_3}_{G_1,H_1,\chi_1}=F^{G_3,H_3,\chi_3}_{G_2,H_2,\chi_2}\circ F^{G_2,H_2,\chi_2}_{G_1,H_1,\chi_1}\) for the special pairs \((H_i,N_i)\) in the three coverings \(G_i\). They state that it is immediate from (3.20). `wellMatchedTransferCompEquiv` is this identity on objects, up to isomorphism, for the transfer of `wellMatchedTransfer`. That transfer is parametrized by Lagrangian subgroups and characters, rather than by central characters, and its matching isomorphisms are explicit. The reduction by Lemma 3.20 to this case, and Corollary 3.21 itself, are not formalized here. [Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
