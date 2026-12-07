# Tori after base change along the maximal unramified fields of a finite extension

Let \(L/F\) be a finite extension of nonarchimedean local fields inside
\(F^{\mathrm{sep}}\), let \(j\colon F^{\mathrm{sep}}\simeq L^{\mathrm{sep}}\) be an
\(L\)-isomorphism, and let \(K=F^{\mathrm{ur}}\to K'=L^{\mathrm{ur}}\) be the induced map
of maximal unramified extensions (`inertiaFixedField`, `inertiaFixedFieldMap`), with
\(K'/K\) finite Galois. The module proves two facts about base change of tori from \(K\)
to \(K'\) that hold when the relevant degrees over \(K\) are prime to \([K':K]\): weak
inducedness is preserved, and a maximal split torus stays maximal split. In both, a
finite Galois extension \(M\) of \(K\) inside \(F^{\mathrm{sep}}\) is replaced by
\(M_2\), the field generated over \(K'\) inside \(L^{\mathrm{sep}}\) by the image of
\(M\) under \(j\) (`transportedCompositum`, module `TameDescent/RamifiedTorusReflection`).

## Main statement

`TameBaseChangeWeaklyInducedStatement` (universe parameter `u`, proved by
`tameBaseChangeWeaklyInduced`) assumes:

- a nonarchimedean local field \(F\), a finite extension \(L\) of \(F\) inside
  \(F^{\mathrm{sep}}\) that is a nonarchimedean local field with valuation extending that
  of \(F\), and an \(L\)-algebra isomorphism \(j\colon F^{\mathrm{sep}}\simeq
  L^{\mathrm{sep}}\);
- an algebra structure \(K\to K'\) on the maximal unramified extensions
  \(K=F^{\mathrm{ur}}\), \(K'=L^{\mathrm{ur}}\) equal to the map induced by \(j\), with
  \(K'/K\) finite Galois;
- a commutative group scheme \(T\) over \(K\) and an intermediate field \(M\) of
  \(F^{\mathrm{sep}}/K\), finite over \(K\), with \([K':K]\) and \([M:K]\) coprime;
- \(M\) is tamely ramified over \(K\) (`IsTamelyRamifiedOverUnramifiedClosure`) and the
  base change \(T_M\) is an induced torus.

It concludes that the base change \(T_{K'}\) is weakly induced
(`IsWeaklyInducedTorus L`): it becomes an induced torus over a finite tamely ramified
extension of \(K'\) inside \(L^{\mathrm{sep}}\).

## Further results

- `natCast_residueField_eq_zero_iff`: a natural number vanishes in the residue field of a
  nonarchimedean local field \(A\) exactly when its value is less than one.
- `ringChar_residueField_eq`: for an extension \(B/A\) of nonarchimedean local fields
  whose valuation extends that of \(A\), the residue fields have the same characteristic.
- `valuation_pow_finrank_eq_norm`: for a finite Galois extension \(E/k\) and a valuation
  \(v\) of \(E\) invariant under \(\operatorname{Gal}(E/k)\),
  \(v(x)^{[E:k]}=v(N_{E/k}(x))\).
- `IsInducedTorus.exists_intermediateField_splitting`: an induced torus over a subfield
  \(k\) of a separably closed field \(C\) splits over an intermediate field of \(C/k\) that
  is finite Galois over \(k\).
- `MaximalUnramified.isMaximalSplitTorus_baseChange_of_coprime`: let \(G\) be a group
  scheme over \(K\), \(i\colon S\to G\) a maximal split torus and \(C\) a centralizer
  datum for \(i\) whose centralizer \(Z\) is a torus split over an intermediate field
  \(E\) of \(F^{\mathrm{sep}}/K\), finite Galois over \(K\), with \([K':K]\) and
  \([E:K]\) coprime. Then the base change \(i_{K'}\colon S_{K'}\to G_{K'}\) is a maximal
  split torus. This is the analogue of `CoprimeMaximalSplitStatement` (module
  `TameDescent/CoprimeSplitRank`) for the field \(K'\), which is not an intermediate
  field of \(F^{\mathrm{sep}}/K\).
- `MaximalUnramified.isTamelyRamified_transportedCompositum`: if \(M\) is finite Galois and
  tamely ramified over \(K\), of degree prime to \([K':K]\), then \(M_2\) is tamely
  ramified over \(K'\).
- `MaximalUnramified.isInducedTorus_transportedCompositum`: if \(M\) is finite Galois over
  \(K\) and \(T_M\) is an induced torus, then \((T_{K'})_{M_2}\) is an induced torus.
- `MaximalUnramified.isWeaklyInducedTorus_baseChange`: the main statement in theorem form.

## Proof

Residue characteristic. The image of \(n\in\mathbb{N}\) in the residue field is zero iff
\(n\) is not a unit of the valuation ring, iff \(v(n)<1\). An extension of valuations
preserves the relation \(v(n)<v(1)\), so both residue fields have the same
characteristic.

Norm and valuation. \(N_{E/k}(x)=\prod_{\sigma}\sigma(x)\) over
\(\operatorname{Gal}(E/k)\) (`Algebra.norm_eq_prod_automorphisms`); invariance of \(v\)
makes all factors have value \(v(x)\), and the Galois group has \([E:k]\) elements
(the multiplicative form of Serre, *Local Fields*, Chapter II, §2, Corollary 4 of
Proposition 3).

Splitting inside \(C\). An induced torus has a finite Galois splitting field \(E/k\)
(Kaletha–Prasad, Definition 2.5.1); a \(k\)-embedding of \(E\) into the separably closed
field \(C\) gives an isomorphic intermediate field, over which the torus is split by the
field-tower isomorphism of base changes.

Maximal split torus. As in `coprimeMaximalSplit`, with \(M_2\) (the transported
compositum of \(E\)) in place of the compositum: restriction
\(\operatorname{Gal}(M_2/K')\to\operatorname{Gal}(E/K)\) is bijective by coprimality
(`transportedCompositum_restrictNormal_bijective`), so every cocharacter of \(Z_{K'}\)
comes from \(K\) (`cocharacterBaseChange_surjective_of_restrictNormal`), the base change
of the largest split subtorus \(S\to Z\) is the largest split subtorus of \(Z_{K'}\)
(`IsLargestSplitSubtorus.baseChange_of_cocharacter_surjective`), and base change of the
centralizer datum (`CentralizerDatum.isRepresentedBy_baseChange`) gives maximal splitness
in \(G_{K'}\).

Tameness. Restriction \(\operatorname{Gal}(M_2/K')\to\operatorname{Gal}(M/K)\) is
bijective by coprimality, so \([M_2:K']=[M:K]\). The residue characteristic \(p\) of
\(F\) does not divide the degree of the tame extension \(M/K\) (`not_dvd_finrank_of_tame`),
and \(L\) has residue characteristic \(p\). The valuation of \(M_2\) is invariant under
\(\operatorname{Gal}(M_2/K')\) (`transportedCompositum_valuation_invariant`), so for
\(x\in M_2\) the value \(v(x)^{[M_2:K']}\) is the value of the norm
\(N_{M_2/K'}(x)\in K'\), which is a value of \(L\) (`fixedFieldValuesFromBase`). Hence
\(M_2/K'\) is tamely ramified with exponent \([M_2:K']\).

Inducedness. Take a finite Galois splitting field \(N\) of \(T_M\) inside
\(F^{\mathrm{sep}}\) (over \(M\)), and let \(N_2\) be the field generated over \(M_2\) by
the image of \(N\) under \(j\); it is finite Galois over \(M_2\) and contains the image of
\(N\). Applying `inducedCommonSplitting` over the base \(M\), to the extensions \(M_2\)
and \(N\) of \(M\) and their common extension \(N_2\), shows that \((T_M)_{M_2}\) is
induced; the field-tower isomorphisms \((T_{K'})_{M_2}\simeq T_{M_2}\simeq (T_M)_{M_2}\)
(`baseChangeFieldTowerIso`) transfer this to \((T_{K'})_{M_2}\).

Weak inducedness. A tamely ramified finite extension \(M/K\) is Galois
(`isGalois_of_isTamelyRamified`); \(M_2\) is finite over \(K'\), tamely ramified and
splits \(T_{K'}\) as an induced torus by the two previous results. The closed statement
is proved by assigning the application of `isWeaklyInducedTorus_baseChange` to the
introduced hypotheses; its binder types agree with those of the theorem up to proof
irrelevance, and the kernel checks the term.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023): induced tori,
Definition 2.5.1; tori and their cocharacter lattices with the Galois action, §2.5;
maximal split tori and their centralizers, §2.6; weakly induced tori, Definition B.6.2.
Serre, *Local Fields* (1979), Chapter II, §2, Corollaries 3 and 4 of Proposition 3
(printed p. 29): conjugate elements have the same valuation, and the valuation of an
element is determined by that of its norm. Serre proves this over a complete discretely
valued field, where invariance comes from uniqueness of the extended valuation;
`valuation_pow_finrank_eq_norm` takes the invariance as a hypothesis instead, which for
the transported composita is `transportedCompositum_valuation_invariant`. The preservation
of weak inducedness and of maximal splitness under the base change \(K\to K'\) of degree
prime to the splitting degrees is not stated in these sources; it is derived here from
Galois descent of cocharacters and the bijectivity of restriction on Galois groups of
transported composita.
