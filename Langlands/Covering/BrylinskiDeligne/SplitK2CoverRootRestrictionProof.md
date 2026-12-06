# Proof that a cover by K₂ restricts to Kubota's cover on the SL₂ of a root

The theorem
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.rootKubotaRestriction`
proves `Langlands.Covering.BrylinskiDeligne.SplitK2Cover.RootKubotaRestrictionStatement`
of the module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestriction`,
with the same universe parameters `u` (the field) and `v` (the group \(E\)) and
no further hypothesis. For every field \(k\), every cover
`S : SteinbergTorusCover q M δ E` of \(G(k)\) by \(K_2(k)\) and every root
\(\alpha\) of the simply connected cover \(C\) of the derived group, it gives a
homomorphism \(f\) from Kubota's cover for the symbol
\(\{a, b\}^{-Q(\alpha^\vee)}\) to \(E\) that lies over `rootSL2Hom q M α`, is the
identity on \(K_2(k)\), and sends the sections at
\(\begin{pmatrix}1 & t\\ 0 & 1\end{pmatrix}\) and
\(\begin{pmatrix}1 & 0\\ t & 1\end{pmatrix}\) to \(\tilde x_\alpha(t)\) and
\(\tilde x_{-\alpha}(t)\).

The proof has two layers. The namespace
`SplitK2Cover.RootKubotaRestriction` builds \(f\) for one cover `S` and one root
\(\alpha\) under the hypothesis `hcoc` that the coroot sections satisfy
Steinberg's cocycle formula at \(\alpha\),
\(s_\alpha(a)s_\alpha(b) = s_\alpha(ab)\{a, b\}^{Q(\alpha^\vee)}\).
`rootKubotaRestriction_of_corootSectionCocycle` derives the statement from
`CorootSectionCocycleStatement`, and `rootKubotaRestriction` supplies that
formula by the theorem `corootSectionCocycleStatement_holds` of the module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverCorootCocycleProof`.

## Notation

Write \(\kappa\) for `rootKubotaSymbol Q α`, \(K\) for `KubotaCover κ`,
\(\mathrm{St}_1\) for the Steinberg group of \(\mathrm{SL}_2\)
(`TypeASteinbergGroup 1 k`), with generators \(x_+(t)\) at the root \((0, 1)\)
and \(x_-(t)\) at the opposite root \((1, 0)\), and
\(L = {}\)`kubotaSteinbergLift κ`\({} : \mathrm{St}_1 \to K\), Kubota's
Steinberg lift. The opposite root \(-\alpha\) of \(C\) is
`(chevalleySteinbergData CD .atLeastTwo).opposite α`.

## A homomorphism from the Steinberg group of SL₂ to E

- `PinnedRankOne.typeARootPoint_simple` and `PinnedRankOne.typeARootPoint_opposite_simple`
  identify the images of \(x_+(t)\) and \(x_-(t)\) in \(\mathrm{SL}_2(k)\) with
  `sl2Upper t` and `sl2Lower t`.
- `rootPairFamily S α` sends the root \((0, 1)\) to
  \(t \mapsto \tilde x_\alpha(t)\) = `S.rootLift α t` and the root \((1, 0)\)
  to \(t \mapsto \tilde x_{-\alpha}(t)\). Its Weyl words
  \(x(a)\,x'(-a^{-1})\,x(a)\) are the Weyl lifts \(\tilde n_{\pm\alpha}(a)\)
  (`weylWord_rootPairFamily_upper`, `weylWord_rootPairFamily_lower`, from
  `SteinbergTorusCover.weylLift_eq`).
- `rootPairFamily_satisfiesSteinbergRelations` checks the defining relations
  of \(\mathrm{St}_1\). Additivity follows from
  `SteinbergTorusCover.rootLift_add`. The rank-one relation
  \(w(a)\,x(u)\,w(-a) = x'(-a^{-2}u)\) follows from
  `SteinbergTorusCover.conj_weylLift_rootLift` at \(\alpha\) and at
  \(-\alpha\). The identity `SteinbergTorusCover.weylLift_neg` gives the inverse
  Weyl lift, and `opposite_involutive` gives \(-(-\alpha) = \alpha\).
- `rootPairHom S α : St₁ →* E` is the homomorphism given by the universal
  property `SteinbergGroup.evaluate`. It sends \(x_+(t)\) to
  \(\tilde x_\alpha(t)\) and \(x_-(t)\) to \(\tilde x_{-\alpha}(t)\)
  (`rootPairHom_upper`, `rootPairHom_lower`).
- `rootPairHom_torusWord` sends the torus word \(h(a) = w(a)w(-1)\) at the
  root \((0, 1)\) to the coroot section \(s_\alpha(a)\)
  (`SteinbergTorusCover.corootSection_eq`).
- `rightHom_comp_rootPairHom` shows that `rootPairHom S α` lies over
  `rootSL2Hom q M α` composed with the projection
  \(\mathrm{St}_1 \to \mathrm{SL}_2(k)\). Both sides agree on the generators by
  `SteinbergTorusCover.rightHom_rootLift`, `rootSL2Hom_upper` and
  `rootSL2Hom_lower`, and `SteinbergGroup.hom_ext` concludes.
- Under `hcoc`, `rootPairHom_torusDefect` sends the torus defect
  \(h(a)h(b)h(ab)^{-1}\) to
  \(s_\alpha(a)s_\alpha(b)s_\alpha(ab)^{-1} = \{a, b\}^{Q(\alpha^\vee)}\), using
  that the image of \(K_2(k)\) is central (`S.central`).

## The kernel of the Steinberg group of SL₂

- `closure_range_symbol` shows that the symbols \(c(a, b)\) generate the symplectic
  symbol group `SymplecticSteinbergK2 F`. The quotient map onto the quotient by
  the subgroup they generate is trivial on the symbols, hence trivial by the
  Library's `SymplecticSteinbergK2.hom_ext`, which applies to commutative codomains.
- `symplecticSteinbergK2_hom_ext` shows that two homomorphisms from the
  symplectic symbol group to an arbitrary group that agree on the symbols
  are equal (`MonoidHom.eq_of_eqOn_dense`).
- Under `hcoc`, `exists_inl_of_mem_ker` shows that for every \(g\) in the kernel \(N\)
  of \(\mathrm{St}_1 \to \mathrm{SL}_2(k)\) there is \(c \in K_2(k)\) with
  \(L(g) = \mathrm{inl}(c)\) in \(K\) and `rootPairHom S α g` \(= {}\)`S.extension.inl c`.
  By `typeARankOneMatsumotoKernel` there is an isomorphism \(e\) from the
  symplectic symbol group onto \(N\) sending each symbol \(c(a, b)\) to the
  torus defect at \((0, 1)\). The homomorphisms \(g \mapsto (L(g),
  \text{rootPairHom}(g))\) composed with \(e\), and \((\mathrm{inl}, \mathrm{S.inl})\)
  composed with the evaluation of the symbol group at
  `kubotaSteinbergCocycle κ` (`SymplecticSteinbergK2.lift`), agree on symbols.
  The value `kubotaSteinbergCocycle κ a b` is \(\kappa(a,b)^{-1} = \{a, b\}^{Q(\alpha^\vee)}\).
  The lemmas `kubotaSteinbergLift_torusDefect_rootKubotaSymbol` and `rootPairHom_torusDefect`
  give the same value for \(L\) and `rootPairHom` on the torus defect. Thus the
  homomorphisms agree, and \(c\) is the evaluation of \(e^{-1}(g)\).

## Kubota's cover as a quotient and the homomorphism f

- `kubotaPairHom κ : K₂(k) × St₁ →* K`, \((c, g) \mapsto \mathrm{inl}(c)\,L(g)\), is
  a homomorphism because \(\mathrm{inl}(c)\) is central in \(K\)
  (`kubotaCover_inl_mem_center`). It covers the projection to
  \(\mathrm{SL}_2(k)\) (`projection_kubotaPairHom`) and is onto
  (`kubotaPairHom_surjective`). For \(x \in K\), choose \(g\) over the image of
  \(x\) in \(\mathrm{SL}_2(k)\) (`typeASteinbergProjection_surjective`). Then
  \(x\,L(g)^{-1}\) lies over \(1\), hence in the image of \(K_2(k)\)
  (`range_inl_eq_ker_projection`).
- `coverPairHom S α : K₂(k) × St₁ →* E`,
  \((c, g) \mapsto \mathrm{S.inl}(c)\cdot\text{rootPairHom}(g)\).
- Under `hcoc`, `ker_kubotaPairHom_le` puts the kernel of `kubotaPairHom κ`
  inside the kernel of `coverPairHom S α`. If \(\mathrm{inl}(c)L(g) = 1\), then \(g\)
  lies in \(N\). By `exists_inl_of_mem_ker` there is \(c'\) with
  \(L(g) = \mathrm{inl}(c')\) and \(\text{rootPairHom}(g) = \mathrm{S.inl}(c')\).
  Injectivity of \(\mathrm{inl}\) gives \(cc' = 1\), so
  \(\mathrm{S.inl}(c)\,\text{rootPairHom}(g) = \mathrm{S.inl}(cc') = 1\).
- `rootKubotaHom S α hcoc : K →* E` is the homomorphism induced on
  \((K_2(k) \times \mathrm{St}_1)/\ker(\text{kubotaPairHom}) \cong K\)
  (`QuotientGroup.lift` composed with the inverse of
  `QuotientGroup.quotientKerEquivOfSurjective`). The lemma `rootKubotaHom_kubotaPairHom`
  gives \(f(\mathrm{inl}(c)L(g)) = \mathrm{S.inl}(c)\,\text{rootPairHom}(g)\).
  Taking \(g = 1\) gives `rootKubotaHom_inl`. Taking \(c = 1\) gives
  `rootKubotaHom_kubotaSteinbergLift`, and with
  `kubotaSteinbergLift_rootGenerator`, which identifies \(L(x_\pm(t))\) with the
  section of Kubota's cover at the image of \(x_\pm(t)\), this gives
  `rootKubotaHom_upper` and `rootKubotaHom_lower`. `rightHom_rootKubotaHom`
  writes \(x = \mathrm{inl}(c)L(g)\) and uses `rightHom_comp_rootPairHom`.
- `exists_rootKubotaHom` packages the four properties of the statement for one
  cover and one root under `hcoc`.

## The final theorems

`rootKubotaRestriction_of_corootSectionCocycle` proves
`CorootSectionCocycleStatement → RootKubotaRestrictionStatement` by applying
`exists_rootKubotaHom` with `hcoc` the instance of the cocycle formula at
`S` and \(\alpha\). `rootKubotaRestriction` applies it to
`corootSectionCocycleStatement_holds`. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Mathematical origin

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
K₂*, Publ. Math. IHÉS 94 (2001), source ID
`brylinski-deligne-2001-central-extensions`, SHA-256
`24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`. Section 11.1,
printed pp. 72–73 (PDF pp. 68–69), with Steinberg's cocycle (11.1.4) and its
value (11.1.5) on printed p. 73 (PDF p. 69), treats the extensions of
\(\mathrm{SL}_2\) by \(K_2\), and §11.2, printed pp. 74–75 (PDF pp. 70–71),
applies 11.1 to the \(\mathrm{SL}_2\)-subgroup of each root. The Lean proof
compares the two extensions through the Steinberg group of
\(\mathrm{SL}_2\) and uses the value (11.1.5) of the cocycle on the torus as `hcoc`.

T. Kubota, *Topological covering of SL(2) over a local field*, J. Math. Soc.
Japan 19 (1967), source ID `kubota-1967-topological-covering-sl2`, SHA-256
`05a9e91bc8a2a7030163941d3cc5d1709c95979bcf08def60aec0e1019e0f92c`. Formula
(2), printed p. 114 (PDF p. 1), gives the factor set used through the Library's
`KubotaCover` and its Steinberg lift.

H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, Ann. Sci. ENS (4) 2 (1969), source ID
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`, §5,
printed pp. 22–31 (PDF pp. 23–32), with Théorème 5.10 and Corollaire 5.11 on
printed p. 30 (PDF p. 31) and Corollaire 5.12(a) on printed p. 31 (PDF p. 32).
Matsumoto gives the kernel presentation over infinite fields and records both
the triviality of the kernel over finite fields (printed p. 23) and the triviality
of finite-field Steinberg cocycles (printed p. 28). The Library's
`typeARankOneMatsumotoKernel` gives the isomorphism over every field from
the symplectic symbol group to the kernel of the projection from the Steinberg
group to \(\mathrm{SL}_2(k)\), sending each symbol \(c(a,b)\) to its torus defect.
Corollaire 5.12(a) also gives the cocycle construction used for `KubotaCover`
and its Steinberg lift.
