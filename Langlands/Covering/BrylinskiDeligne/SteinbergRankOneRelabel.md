# Relabelling the root indices of a rank-one Steinberg presentation

The module `Langlands.Covering.BrylinskiDeligne.SteinbergRankOneRelabel` shows that the
rank-one Steinberg group, its torus-defect quotient and Matsumoto's kernel comparison
can be moved along a renaming of the root indices that respects the opposite maps.

## Setting

Let `D₁ : SteinbergPresentationData ι₁` and `D₂ : SteinbergPresentationData ι₂` be
presentation data, let \(F\) be a field, and let \(e:\iota_1\to\iota_2\) satisfy
\(e(-i)=-e(i)\). Here \(-i\) is `D₁.opposite i` and \(-e(i)\) is
`D₂.opposite (e i)`. In the rank-one branch (`D.rank = .one`) the Steinberg relations are
root additivity (A) and the Weyl conjugation relation (B′):
\(w_\alpha(a)\,x_\alpha(u)\,w_\alpha(-a)=x_{-\alpha}(-a^{-2}u)\), where
\(w_\alpha(a)=x_\alpha(a)\,x_{-\alpha}(-a^{-1})\,x_\alpha(a)\). The torus relations
(C) say that \(h_\alpha(a)=w_\alpha(a)\,w_\alpha(-1)\) is multiplicative in \(a\). Apart from
the generators and the field operations, all three involve only the opposite map. The
commutator data of `D₁` and `D₂` do not appear.

## Words

For a family \(x:\iota_2\to F\to G\) in a group \(G\), the theorems
`SteinbergPresentationData.weylWord_comp`, `torusWord_comp` and `torusDefectWord_comp`
say that the Weyl word, the torus word and the torus defect
\(h_i(a)h_i(b)h_i(ab)^{-1}\) of the composite family \(j\mapsto x_{e(j)}\) at \(i\) are
the corresponding words of \(x\) at \(e(i)\). The proofs unfold the definitions and use
\(e(-i)=-e(i)\).

`satisfiesSteinbergRelations_comp` assumes that both data are in the rank-one branch. If
\(x\) satisfies the Steinberg relations of `D₂`, then \(j\mapsto x_{e(j)}\) satisfies those
of `D₁`. Additivity transfers directly. For (B′), the Weyl words are rewritten by
`weylWord_comp`, and the opposite index on the right-hand side by \(e(-i)=-e(i)\).
`satisfiesTorusRelations_comp` transfers (C) through `torusWord_comp`.

## Homomorphisms and equivalences

Assume `h₁ : D₁.rank = .one` and `h₂ : D₂.rank = .one`.

- `SteinbergGroup.relabel h₁ h₂ e he` is the homomorphism
  `SteinbergGroup F D₁ →* SteinbergGroup F D₂` given by `SteinbergGroup.evaluate` on
  \(x_j(t)\mapsto x_{e(j)}(t)\). `relabel_rootGenerator` records its value on generators.
  `relabel_torusDefect` says that it sends the torus defect at \(i\) to the torus defect
  at \(e(i)\); this follows from `SteinbergPresentationData.map_torusDefectWord` and
  `torusDefectWord_comp`.
- `relabel_comp_relabel` says that relabelling along \(e\) and then \(e'\) is relabelling
  along \(e'\circ e\). Both sides agree on generators (`SteinbergGroup.hom_ext`).
- For an equivalence \(e:\iota_1\simeq\iota_2\) with \(e(-i)=-e(i)\), the inverse
  \(e^{-1}\) also commutes with the opposite maps. `SteinbergGroup.relabelEquiv` is the
  multiplicative equivalence built from the relabellings along \(e\) and \(e^{-1}\).
  The two composites are relabellings along the identity, so they are identities by
  `relabel_comp_relabel` and `hom_ext`. `relabelEquiv_apply` says that it applies
  `relabel`.
- `TorusDefectQuotient.relabel`, `relabel_rootGenerator`, `relabel_comp_relabel`,
  `relabelEquiv` and `relabelEquiv_apply` are the same constructions for the torus-defect
  quotients. They use `TorusDefectQuotient.evaluate`, `satisfiesTorusRelations_comp`
  and `TorusDefectQuotient.hom_ext`.

## Matsumoto's kernel comparison

`SteinbergGroup.HasMatsumotoKernel.comp_mulEquiv` transports `HasMatsumotoKernel`. Let
\(q\) be a homomorphism out of `SteinbergGroup F D₂` with the comparison for a set of
roots \(R_2\) and a symbol map. Let
\(f\) be a multiplicative equivalence `SteinbergGroup F D₁ ≃* SteinbergGroup F D₂`.
Let \(\sigma:\iota_1\to\iota_2\) send a set \(R_1\) into \(R_2\), and let \(f\) carry
the torus defect at each \(i\in R_1\) to the torus defect at \(\sigma(i)\). Then
`q.comp f.toMonoidHom` has the comparison for \(R_1\) and the same symbol map.

The proof uses that \(x\) lies in the kernel of \(q\circ f\) exactly when \(f(x)\) lies in
the kernel of \(q\). Centrality transfers because \(f\) is a bijective homomorphism. The
equivalence onto the new kernel is the old one followed by \(f^{-1}\) restricted to the
kernels. A symbol goes to \(f^{-1}\) of the torus defect at \(\sigma(i)\), which is the
torus defect at \(i\).

## Source

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, AMS (2016),
`steinberg-2016-lectures-chevalley-groups`, SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`. Chapter 6, Theorem
8(b), printed p. 43 (PDF p. 56), gives the rank-one relations (A), (B′) and (C). The
relabelling statements are elementary consequences of the form of these relations. The
comparison `HasMatsumotoKernel` is defined in
`Langlands.Covering.BrylinskiDeligne.MatsumotoKernel` after H. Matsumoto, *Sur les
sous-groupes arithmétiques des groupes semi-simples déployés*, Ann. Sci. ENS (4) 2 (1969),
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`. The Steinberg cocycle
at a root is defined on printed pp. 25–26 (PDF pp. 26–27), and Corollary 5.11, printed
pp. 30–31 (PDF pp. 31–32), identifies the kernel in symplectic type with the abelian group
generated by symbols \(c(x,y)\) subject to the relations (S 1), (S 2) and (S 3). Matsumoto
works over an infinite field there (printed p. 30); the relabelling statements of this
module do not depend on that hypothesis.
