# Full faithfulness of the incarnation of bisector data

This module proves `Langlands.Covering.BrylinskiDeligne.incarnationFullyFaithful :
IncarnationFullyFaithfulStatement.{u}`. The statement is in the module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverExistence`. Take a field `F : Type u`, a group
scheme `G` over `Spec F` with `[IsAffineHom G.X.hom]` and a split pinning `p`, a Weyl-invariant
quadratic form `Q` and two bisector data `δ₁ = (D₁, η₁)` and `δ₂ = (D₂, η₂)` for `Q`. The
statement says that `ξ ↦ ξ.incarnation`, from `BisectorDatum.Hom δ₁ δ₂` to
`LatticeDatum.Iso δ₁.incarnation δ₂.incarnation`, is bijective.

The proof uses no hypotheses beyond those of the statement. Its only axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Notation

Write \(Y\) for the cocharacter lattice `cocharacterLattice p.torus` and \(E_i\) for
`δᵢ.Carrier`, the group \(Y\times F^\times\) with
\((y_1,a_1)(y_2,a_2)=(y_1+y_2,\,a_1a_2(-1)^{D_i(y_1,y_2)})\). The point \((y,a)\) is
`LatticeSignExtension.mk F Dᵢ y a`, and \(\iota(a)=(0,a)\) is the inclusion `inl` of the
extension `LatticeSignExtension.groupExtension F Dᵢ`, which is the extension of
`δᵢ.incarnation`.

The module `LatticeDatum` defines the incarnation of a morphism \(\xi\) of bisector data as the
equivalence \((y,a)\mapsto(y,a\,\xi(y))\) (`BisectorDatum.Hom.incarnation_equiv_mk`). An
isomorphism \(\varphi\) of the incarnations consists of an equivalence of extensions
\(\varphi\colon E_1\to E_2\) over \(Y\) that fixes \(\iota(F^\times)\), and the condition
`comparison_comm` that its pullback to the coroot lattice carries the comparison of
`δ₁.incarnation` to that of `δ₂.incarnation`.

## Two identities in the sign extension

In the namespace `LatticeSignExtension`, for any integral bilinear form \(D\):

- `inl_mul_mk`: \(\iota(a)\,(y,b)=(y,ab)\), from the group law, since \(D(0,y)=0\).
- `mk_eq_inl_mul`: \((y,a)=\iota(a)\,(y,1)\), the case \(b=1\).

## Injectivity

`BisectorDatum.Hom.incarnation_injective`. If \(\xi\) and \(\xi'\) have the same incarnation,
compare the coefficients of the images of \((y,1)\): they are \(\xi(y)\) and \(\xi'(y)\).
Hence \(\xi=\xi'\) by `BisectorDatum.Hom.ext`.

## Surjectivity

Fix an isomorphism \(\varphi\) of the incarnations. All declarations below are in the namespace
`BisectorDatum.Hom`.

1. `ofIncarnationFun φ`: the function \(\xi_\varphi\colon Y\to F^\times\) with
   \(\xi_\varphi(y)\) the coefficient of \(\varphi(y,1)\).
2. `iso_equiv_mk_one`: \(\varphi(y,1)=(y,\xi_\varphi(y))\). The equivalence commutes with the
   projections to \(Y\) (`GroupExtension.Equiv.rightHom_map`), so \(\varphi(y,1)\) has lattice
   coordinate \(y\).
3. `iso_equiv_mk`: \(\varphi(y,a)=(y,a\,\xi_\varphi(y))\). Write \((y,a)=\iota(a)(y,1)\). Then
   \(\varphi\) is multiplicative and fixes \(\iota(a)\) (`GroupExtension.Equiv.map_inl`), and
   `inl_mul_mk` gives the result.
4. `ofIncarnationFun_map_add`: condition (a),
   \(\xi_\varphi(y_1+y_2)\,\xi_\varphi(y_1)^{-1}\xi_\varphi(y_2)^{-1}=(-1)^{D_1(y_1,y_2)-D_2(y_1,y_2)}\).
   Write \(s_i=(-1)^{D_i(y_1,y_2)}\). Apply \(\varphi\) to
   \((y_1,1)(y_2,1)=(y_1+y_2,s_1)\). By step 3 the left side goes to
   \((y_1+y_2,\,s_1\,\xi_\varphi(y_1+y_2))\). By step 2 the right side goes to
   \((y_1,\xi_\varphi(y_1))(y_2,\xi_\varphi(y_2))=(y_1+y_2,\,\xi_\varphi(y_1)\xi_\varphi(y_2)s_2)\).
   Comparing coefficients, the defect of \(\xi_\varphi\) is \(s_1^{-1}s_2\). The private lemma
   `negOne_zpow_sub` gives \((-1)^{n_1-n_2}=(-1)^{n_2}((-1)^{n_1})^{-1}\), because
   \((-1)^{2(n_1-n_2)}=1\). So the defect is \((-1)^{D_1(y_1,y_2)-D_2(y_1,y_2)}\).
5. `ofIncarnationFun_simpleCoroot`: condition (b),
   \(\xi_\varphi(\alpha^\vee)=\eta_2(\alpha^\vee)/\eta_1(\alpha^\vee)\) for every simple coroot
   \(\alpha^\vee\). Apply `comparison_comm` to the distinguished lift
   `simpleCorootLift p (corootPolarization p Q.form) i` and take first coordinates
   (`pullbackExtensionCongr_apply_coe`). By `incarnation_comparison_simpleCorootLift` for
   \(\delta_1\) and \(\delta_2\), this gives
   \(\varphi(\alpha^\vee,\eta_1(\alpha^\vee))=(\alpha^\vee,\eta_2(\alpha^\vee))\). By step 3 the
   left side is \((\alpha^\vee,\eta_1(\alpha^\vee)\,\xi_\varphi(\alpha^\vee))\). Comparing
   coefficients gives (b).
6. `ofIncarnation φ : Hom δ₁ δ₂`: the morphism with function \(\xi_\varphi\), conditions (a) and
   (b) being steps 4 and 5. `ofIncarnation_toFun` unfolds it.
7. `incarnation_ofIncarnation`: \((\text{ofIncarnation }\varphi).\text{incarnation}=\varphi\).
   By `LatticeDatum.Iso.ext` it suffices to compare the equivalences on every point \((y,a)\),
   and both send it to \((y,a\,\xi_\varphi(y))\), by `incarnation_equiv_mk` and step 3.

`incarnationEquiv : Hom δ₁ δ₂ ≃ LatticeDatum.Iso δ₁.incarnation δ₂.incarnation` packages the
incarnation and `ofIncarnation` as mutually inverse maps. `incarnationFullyFaithful` combines
`incarnation_injective` with the surjectivity of step 7.

## Comparison with Gan–Gao

Gan and Gao define the category \(\mathrm{Bis}_{G,Q}\) of pairs \((D,\eta)\) and its morphisms,
the functions \(\xi\colon Y\to F^\times\) with conditions (a) and (b), composed by pointwise
multiplication. These are `BisectorDatum` and `BisectorDatum.Hom`. Their incarnation functor
\(\mathrm{Inc}_G\colon\mathrm{Bis}_G\to\mathrm{BD}_G\to\mathrm{CExt}(G,K_2)\) is the composite
of two functors. The first sends \((D,\eta)\) to the triple \((Q,E,f)\) with
\(E=Y\times F^\times\), the sign group law and
\(f(s_{Q_{sc}}(\alpha^\vee))=(\alpha^\vee,\eta(\alpha^\vee))\); this is
`BisectorDatum.incarnation`. The second is a quasi-inverse of the equivalence of their
Theorem 2.4, whose category \(\mathrm{BD}_G\) has as morphisms between triples with the same
\(Q\) the isomorphisms of extensions compatible with \(f\), that is `LatticeDatum.Iso`. They
state that, with their morphisms, \(\mathrm{Inc}_G\) is fully faithful, and give no proof.
Since the second functor is an equivalence, this is full faithfulness of the first functor,
which is what `IncarnationFullyFaithfulStatement` expresses for one \(Q\) at a time.

The Lean proof is the direct computation above. It reads off \(\xi\) from the image of
\((y,1)\), condition (a) from the group laws, and condition (b) from the comparison at the
distinguished simple-coroot lifts.

## Source

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), 187–275. §2.6 "Bisectors and Incarnation", printed
  pp. 200–201 (one-based PDF pp. 218–219 of the volume), and Theorem 2.4 on printed p. 199
  (PDF p. 217). Printed p. 200 has the category
  \(\mathrm{Bis}_G=\bigcup_Q\mathrm{Bis}_{G,Q}\), conditions (a) and (b), the composition and
  the incarnation functor on objects; printed p. 201 has the statement that the functor is
  fully faithful. Theorem 2.4 describes the category \(\mathrm{BD}_G\) of triples
  \((Q,E,f)\) and its morphisms. Source ID `gan-gao-2018-langlands-weissman-program`, SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
