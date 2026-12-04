# Splittings of the fundamental extension and distinguished splittings

This module formalizes Gan–Gao §6.1–6.4 (Lemma 6.1, Proposition 6.5 and Theorem 6.6).
It asks when the fundamental extension \(E_1+E_2\) of
\(F^\times/F^{\times n}\) by \(\operatorname{Hom}(Y_{Q,n}/Y^{sc}_{Q,n},\mathbb C^\times)\) splits.
The extension is built in `Langlands.Covering.Dual.FundamentalExtension` and
`Langlands.Covering.BrylinskiDeligne.FundamentalExtension`. The module also describes how
its splittings act on the L-group extension of `Langlands.Covering.BrylinskiDeligne.LocalLGroup`.

Everything below is proved except two declarations, `SplittingFunctionBijectiveStatement`
and `DistinguishedSplittingExistsStatement`. These are Prop-valued statements, and this file
does not prove them.

## Split pushout–pullback extensions

In the namespace `Langlands.Covering.Dual`, let `S : GroupExtension Z E A` be an extension
whose kernel is central (`hS`), and take `ζ : Z →* Subgroup.center G` and `ρ : W →* A`. A
splitting `s` of `S` induces the splitting `pushoutPullbackSplitting S hS ζ ρ s` of the
pushout–pullback extension of `W` by `G`.

- `commute_inl_pushoutPullbackSplitting`: the image of `G` commutes with every value of the
  induced splitting. The pushout–pullback is a subgroup of the product of the central
  pushout and `W`. The image of \(g\in G\) is the pair of \(g\) in the central pushout and
  \(1\in W\). The value of the splitting at \(w\) is the pair of the image of
  \(s(\rho(w))\in E\) in the central pushout (`centralPushoutFromOld`) and \(w\). In the
  central pushout the image of `G` commutes with the image of `E` elementwise
  (`centralPushout_commute`). In the `W`-coordinate, \(1\cdot w=w\cdot 1\).
- `pushoutPullbackProdEquiv S hS ζ ρ s : G × W ≃* PushoutPullback S hS ζ ρ` sends
  \((g,w)\) to \(g\cdot s(w)\) (`pushoutPullbackProdEquiv_apply`). It is a homomorphism
  because the two images commute. It is injective because \(g\cdot s(w)=1\) forces \(w=1\)
  and then \(g=1\). It is surjective because \(z\cdot s(\pi(z))^{-1}\) lies in the kernel.

## Splitting families of first-twist data

Let `D : FirstTwistData A L`, with pairing \(h=\) `D.pairing`, first-twist cocycle
\(c_1=\) `D.c₁` and sublattice \(M=\) `D.M`. Let
`S : GroupExtension A E (Multiplicative (L ⧸ D.M))` be an extension whose middle group `E`
is commutative. Write `D.Character` for the character group
\(\operatorname{Hom}(L/M,\mathbb C^\times)\).

- `exists_fundamentalMk_sectionMap`: every point of the fundamental extension over \(a\) is
  the class of \((s_1(a),(a,\chi))\). Here \(s_1=\) `D.sectionMap` is the coordinate section of
  the first twist, and \(\chi\) is a character of `E` restricting to \(h(\cdot,a)\) along
  `S.inl`. `fundamentalMk_sectionMap_inj` shows that this \(\chi\) is unique. If two such
  classes agree, the Baer-sum relation is given by some \(\psi\in\) `D.Character`. Comparing
  first coordinates gives \(\psi=1\), and then the second coordinates agree.
- `SplittingFamily D S` is the structure of a family \(a\mapsto\tilde\chi_a\) of characters
  of `E`. It requires \(\tilde\chi_a\circ\) `S.inl` \(=h(\cdot,a)\) (`map_inl`) and
  \(\tilde\chi_{aa'}=(c_1(a,a')\circ\) `S.rightHom`\()\cdot\tilde\chi_a\tilde\chi_{a'}\)
  (`map_mul`). These are the hypotheses of `fundamentalSplitting`.
- `SplittingFamily.splitting` is the splitting \(a\mapsto[(s_1(a),(a,\tilde\chi_a))]\)
  (`splitting_apply`). `ofSplitting` recovers the family of a splitting by the two lemmas
  above. `splitting_ofSplitting` and `ofSplitting_splitting` show that the two maps are
  inverse, and `splittingEquiv` (with `splittingEquiv_apply`) is the resulting bijection
  between splitting families and splittings of `D.fundamentalExtension S`. This is the
  first step of Gan–Gao, Lemma 6.1.
  For each \(a\), Gan–Gao choose an extension \(\tilde\chi_a\) of the character
  \(\chi_a\), and the condition \(c_2=c_1\) on the cocycle of these choices is the
  multiplicativity law above.
- `SplittingFamily.twist χ φ` multiplies a family by a homomorphism
  `φ : A →* D.Character`: \(a\mapsto(\varphi(a)\circ\) `S.rightHom`\()\cdot\tilde\chi_a\)
  (`twist_apply`). `splitting_twist` shows that the splitting of the twisted family is
  \(a\mapsto\varphi(a)\cdot s(a)\).
- `SplittingFamily.existsUnique_twist`: any two splitting families differ by a unique
  twist. This is Gan–Gao, Proposition 6.5 (iii), with \(\operatorname{Hom}(A,\)
  `D.Character`\()\) in place of \(\operatorname{Hom}(F^\times/F^{\times n},Z(\overline G^\vee))\).
  The quotient \(\tilde\chi'_a\tilde\chi_a^{-1}\) is trivial on `S.inl`, so it factors
  through `S.rightHom`, and the factorization is multiplicative in \(a\) because both
  families have the same defect \(c_1\). Gan–Gao state (iii) under the hypothesis of
  (ii), which guarantees that a splitting exists. The Lean result compares two given
  families and needs no hypothesis.
- `SplittingFamily.lGroupSplitting χ ζ ρ` is the splitting of `D.lGroupExtension S ζ ρ`
  induced by `χ.splitting`. `lGroupSplitting_ker` shows that it agrees with
  `lGroupKerSplitting` on the kernel of `ρ`.

## Lattice data

For a lattice datum `𝔈 : LatticeDatum p Q E`, `n` with `[NeZero n]` and a pairing
`h : UnitsModPow F n →* UnitsModPow F n →* ℂˣ`, `SplittingCharacterFamily 𝔈 n h` is
`(firstTwistData Q n h).SplittingFamily (secondTwistLatticeExtension 𝔈 n)`. A family consists
of characters \(\tilde\chi_a\) of \(E_{Q,n}/s_f(Y^{sc}_{Q,n})\) for
\(a\in F^\times/F^{\times n}\). They extend \(h(\cdot,a)\), and their defect is
\(c_1(a,a')(y)=h(a,a')^{Q(y)}\). `fundamentalSplittingEquiv` identifies these families with
the splittings of `fundamentalExtension 𝔈 n h`.

## Bisector data and splitting functions

Let `δ : BisectorDatum p Q` be a bisector datum \((D,\eta)\), with incarnation
`δ.incarnation`. The extension of this incarnation is the sign extension of \(Y\) by
\(F^\times\), with group law \((y_1,1)(y_2,1)=(-1)^{D(y_1,y_2)}(y_1+y_2,1)\). The module
`Langlands.Covering.BrylinskiDeligne.SecondTwistLattice` builds from it, in three steps, the
group on which splitting families live:

1. the pullback of the sign extension to \(Y_{Q,n}\), an extension of \(Y_{Q,n}\) by
   \(F^\times\) (`congruencePullback`) whose points over \(y\) are pairs \((e,y)\) with \(e\)
   in the sign extension over \(y\);
2. its pushout along \(F^\times\to F^\times/F^{\times n}\), the group \(E_{Q,n}\)
   (`CongruenceExtension`), an extension of \(Y_{Q,n}\) by \(F^\times/F^{\times n}\) into
   which the pullback maps by `toCongruenceExtension`;
3. the quotient \(E_{Q,n}/s_f(Y^{sc}_{Q,n})\) by the image of the splitting \(s_f\) over
   \(Y^{sc}_{Q,n}\), an extension of \(Y_{Q,n}/Y^{sc}_{Q,n}\) by \(F^\times/F^{\times n}\)
   (`secondTwistLatticeExtension`).

Below, \([x]\) is the class in \(F^\times/F^{\times n}\) of \(x\in F^\times\). The kernel of
\(E_{Q,n}\) and of its quotient is \(F^\times/F^{\times n}\), so there a sign \(-1\) or a
value of \(\eta\) enters only through its class.

- `bisectorCongruencePoint δ n y` is the point \(((y,1),y)\) of the pullback over
  \(y\in Y_{Q,n}\). `bisectorLatticePoint δ n y` is the class in
  \(E_{Q,n}/s_f(Y^{sc}_{Q,n})\) of its image in \(E_{Q,n}\); it is also written \((y,1)\).
  `bisectorCongruencePoint_mul` gives the product formula
  \((y_1,1)(y_2,1)=(-1)^{D(y_1,y_2)}\,(y_1+y_2,1)\) in the pullback, with
  \(-1\in F^\times\). `bisectorLatticePoint_mul` gives
  \((y_1,1)(y_2,1)=[-1]^{D(y_1,y_2)}\,(y_1+y_2,1)\) in the quotient.
  `rightHom_bisectorLatticePoint` gives the image in \(Y_{Q,n}/Y^{sc}_{Q,n}\) as the class
  of \(y\).
- `modifiedSimpleCorootPoint_incarnation`: for a simple root \(\alpha\), the point of the
  pullback that defines \(s_f\) over \(\alpha^\vee_{Q,n}=n_\alpha\alpha^\vee\) is
  \(\eta(n_\alpha\alpha^\vee)\cdot((\alpha^\vee_{Q,n},1),\alpha^\vee_{Q,n})\), with
  \(\eta(n_\alpha\alpha^\vee)\in F^\times\). This follows from
  `incarnation_comparison_modifiedSimpleCorootLift`. Since \(s_f(\alpha^\vee_{Q,n})\) is
  divided out, `inl_mul_bisectorLatticePoint_modifiedSimpleCoroot` concludes that
  \([\eta(\alpha^\vee_{Q,n})]\cdot(\alpha^\vee_{Q,n},1)=1\) in the quotient.
- `SplittingFunction δ n h` is the structure of a function
  \(\chi:F^\times/F^{\times n}\times Y_{Q,n}\to\mathbb C^\times\) with
  1. (b) \(\chi(a,y_1)\chi(a,y_2)=\chi(a,y_1+y_2)\,h(-1,a)^{D(y_1,y_2)}\);
  2. (c) \(\chi(a,y)\chi(b,y)=\chi(ab,y)\,h(a,b)^{Q(y)}\);
  3. (d) \(\chi(a,\alpha^\vee_{Q,n})=h(\eta(\alpha^\vee_{Q,n}),a)^{-1}\) for every simple root
     \(\alpha\).

  These are conditions (b)–(d) of Gan–Gao, Lemma 6.1. Condition (a), invariance under
  \(a\mapsto ab^n\), is built into the domain \(F^\times/F^{\times n}\).

  The Lean conditions differ from the printed ones in three ways.
  - In (b), Gan–Gao write \((a,a)_n^{D(y_1,y_2)}\). They derive it as
    \(\chi_a(-1)^{D(y_1,y_2)}\), and \(\chi_a(-1)=h(-1,a)\) is the value used here. For the
    Hilbert symbol, \((-1,a)_n=(a,a)_n\).
  - In (c), the exponent agrees with the printed one, but the sign is not the one the
    construction gives directly. The multiplicativity law of a family, read at \((y,1)\),
    is \(\chi(ab,y)=h(a,b)^{Q(y)}\chi(a,y)\chi(b,y)\), so it gives \(h(a,b)^{-Q(y)}\) on
    the right of (c). This equals \(h(a,b)^{Q(y)}\) because \(n\) divides
    \(2Q(y)=B(y,y)\) for \(y\in Y_{Q,n}\) and \(h(a,b)^n=1\)
    (the private lemma `pairing_zpow_mul_self`).
  - In (d), Gan–Gao write \((a,\eta(\alpha^\vee_{Q,n}))_n\), while the Lean condition is
    \(h(\eta(\alpha^\vee_{Q,n}),a)^{-1}\). The inverse comes from the relation
    \([\eta(\alpha^\vee_{Q,n})]\cdot(\alpha^\vee_{Q,n},1)=1\) above, and the order of the
    arguments from \(\tilde\chi_a\circ\) `S.inl` \(=h(\cdot,a)\). The two forms agree for a
    pairing with \(h(x,y)\,h(y,x)=1\). For example, if \(h(x,y)=\varepsilon((x,y)_n)\) then
    \(h(\eta,a)^{-1}=\varepsilon((a,\eta)_n)\), because the Hilbert symbol satisfies
    \((x,y)_n(y,x)_n=1\).
- `SplittingCharacterFamily.toSplittingFunction` sends a family to
  \(\chi(a,y)=\tilde\chi_a((y,1))\) (`toSplittingFunction_apply`). It proves (b) from the
  product formula, (c) from the multiplicativity law of the family, and (d) from
  `inl_mul_bisectorLatticePoint_modifiedSimpleCoroot`.
- `SplittingFunctionBijectiveStatement.{u}` states that this map is bijective for every
  field `F : Type u`, split pinning, Weyl-invariant `Q`, bisector datum, `n` and pairing `h`.
  This is the second step of Gan–Gao, Lemma 6.1. The quotient
  \(E_{Q,n}/s_f(Y^{sc}_{Q,n})\) is generated by the image of \(F^\times/F^{\times n}\)
  and the points \((y,1)\). A family is therefore determined by its splitting function, and
  (b)–(d) are exactly the conditions under which a splitting function defines characters
  with the required restriction and defect. Section 6 of Gan–Gao assumes throughout that
  the bisector is fair. The argument for Lemma 6.1 does not use fairness, and the statement
  does not assume it. The module states this bijectivity and does not prove it.

## Distinguished splittings

- `SplittingFunction.IsDistinguished` requires \(\chi(a,ny)=1\) for every
  \(a\in F^\times/F^{\times n}\) and every \(y\in Y\). Note that \(ny\in Y_{Q,n}\) by
  `smul_mem_congruenceLattice`. This is condition (a″) of Gan–Gao §6.4. Through the
  correspondence of §6.1, a splitting function is a genuine character of the covering
  torus \(\overline T_{Q,n}\) with \(y(a)\mapsto\chi(a,y)\), and (a″) asks this character to
  be trivial on \(\tilde g(y(a))=(ny)(a)\). Condition (d′) is condition (d) above.
- `distinguishedCentre Q n` is the subgroup
  \(Z^\heartsuit(\overline G^\vee)=\operatorname{Hom}(Y_{Q,n}/J,\mathbb C^\times)\), where
  \(J=nY+Y^{sc}_{Q,n}\). It is realized as the group of characters of
  \(Y_{Q,n}/Y^{sc}_{Q,n}\) that are trivial on the classes of \(ny\) for \(y\in Y\).
- `SplittingCharacterFamily.isDistinguished_twist_iff`: if a family is distinguished, its
  twist by \(\varphi\) is distinguished exactly when \(\varphi\) takes values in
  \(Z^\heartsuit\). The twist multiplies \(\chi(a,ny)\) by \(\varphi(a)\) evaluated at the
  class of \(ny\).
- `SplittingCharacterFamily.existsUnique_distinguished_twist`: two distinguished families
  differ by a unique homomorphism \(F^\times/F^{\times n}\to Z^\heartsuit\). This is
  Gan–Gao, Theorem 6.6 (ii), stated through
  \(\operatorname{Hom}(F^\times/F^{\times n},Z^\heartsuit)\) rather than
  \(\operatorname{Hom}(W_F,Z^\heartsuit[n])\). Gan–Gao assume that \(\eta_n\) extends to
  \(Y\), which guarantees that distinguished splittings exist. The Lean result compares two
  given distinguished families, so it needs neither this hypothesis nor fairness, and it
  holds for every field and pairing.

## Existence over `p`-adic fields

- `Bisector.IsFair p D` says that \(D(\alpha^\vee,y)\) and \(D(y,\alpha^\vee)\) are even for
  every \(y\in Y\) and every simple coroot \(\alpha^\vee\) with \(Q(\alpha^\vee)\) even. This
  is Gan–Gao §2.7 and Weissman, Definition 2.11. Weissman's bisectors take values in
  \(\mathbb Z/2\mathbb Z\), and his condition \(C(\alpha^\vee,y)=C(y,\alpha^\vee)=0\) is
  the condition here read modulo 2.
- `BisectorDatum.EtaExtends δ n` says that the composite of
  \(\eta:Y^{sc}\to F^\times\) with \(F^\times\to F^\times/F^{\times n}\) extends to a
  homomorphism on \(Y\) through `corootLatticeHom p`. This is the hypothesis of Gan–Gao,
  Theorem 6.6.
- `DistinguishedSplittingExistsStatement.{u}` considers `F : PadicField.{u} p`, a split pinned
  group, a Weyl-invariant `Q` and a bisector datum `δ` with \(D\) fair and \(\eta_n\)
  extending to \(Y\). For `hζ : (primitiveRoots n F.Carrier).Nonempty` and any character
  `ε : rootsOfUnity n F.Carrier →* ℂˣ`, it states that some splitting family for
  `complexHilbertPairing F n hζ ε` is distinguished. This is Gan–Gao, Theorem 6.6 (i).
  The module states it and does not prove it.

  The statement covers `p`-adic fields only, the fields `PadicField p` (finite extensions
  of \(\mathbb Q_p\)). It does not cover local fields of positive characteristic or the
  archimedean fields, although Gan–Gao work over any local field.

  Gan–Gao prove it through Proposition 6.5 (ii) and Obstructions 1–3 (§6.2, §6.4). The
  covering torus \(\overline T_{Q,n}\) is abelian. When \(\eta_n\) extends to \(Y\), the
  subgroup generated by the images of \(\tilde g\) and \(s_\eta\) meets the image of
  \(\mu_n\) trivially. A character of \(\mu_n\) then extends to a character of
  \(\overline T_{Q,n}\) that is trivial on that subgroup. Fairness gives (6.2), the formula
  \(s_\eta(y(a))=y(a)\cdot(\eta(y),a)_n\) on all of \(Y^{sc}_{Q,n}\). In Gan–Gao the
  characters \(\chi_a\) take values in \(\mu_n\), and genuine characters restrict to
  \(\mu_n(F)\) through its inclusion in \(\mathbb C^\times\). This corresponds to an
  injective `ε`. The extension argument applies to any character of \(\mu_n(F)\), and the
  statement takes an arbitrary `ε`.

## The local L-group

For `F : PadicField.{0} p`, a lattice datum `𝔈` and a splitting family `χ` for
`complexHilbertPairing F n hζ ε`:

- `SplittingCharacterFamily.localLGroupSplitting F χ` is the splitting
  \(W_F\to{}^L\overline G\), \(w\mapsto(s(\mathrm{rec}(w)),w)\), of `localLGroupExtension`.
  `localLGroupSplitting_ker` shows that it agrees with `localLGroupKerSplitting` on
  \(W_{F,n}\).
- `SplittingCharacterFamily.localLGroupEquiv F χ` is the isomorphism
  \(\overline G^\vee\times W_F\cong{}^L\overline G\), \((g,w)\mapsto g\cdot s(w)\)
  (`localLGroupEquiv_apply`).

These are Gan–Gao, Theorem 6.6 (iii). Gan–Gao state it for distinguished splittings, but
the construction uses only the splitting of \(E_1+E_2\), and here it is given for every
splitting family.

## Sources

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018).
  - §2.7, printed p. 202 (one-based PDF p. 220 of the volume): fair bisectors.
  - §6.1–6.4, printed pp. 218–221 (one-based PDF pp. 236–239). The extensions
    \(\tilde\chi_a\) and the group law of \(\tilde E_{Q,n}\) are on printed p. 218
    (PDF p. 236). Lemma 6.1 and conditions (a′) and (d′) are on printed p. 219 (PDF
    p. 237). Formula (6.2), Obstructions 1 and 2 and Proposition 6.5 are on printed
    p. 220 (PDF p. 238). Condition (a″), the definition of distinguished splittings,
    Obstruction 3 and Theorem 6.6 are on printed p. 221 (PDF p. 239).

  The retained file is the whole Astérisque volume, in which the one-based PDF page is the
  printed page plus 18. The source ID is `gan-gao-2018-langlands-weissman-program`,
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- Martin H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math.
  696 (2014), 89–141. Definition 2.2 (bisectors) is on printed p. 98 (one-based PDF
  p. 10). Definition 2.11 and Proposition 2.12 (fair bisectors) are on printed p. 102 (PDF
  p. 14). The source ID is `weissman-2014-split-metaplectic-groups`, SHA-256
  `52b8015c678377f6f0d2e9d9995558ba8a77a8fc870bce5c252c0decb1db78b3`.
