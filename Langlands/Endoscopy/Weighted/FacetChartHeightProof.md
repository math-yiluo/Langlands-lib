# Rational characters identify the fixed centre of an inherited chart

This module proves `Langlands.Endoscopy.Weighted.Facet.chartHeightStatement`, a proof of
`Facet.ChartHeightStatement` from `FacetInheritedTop`. That statement is one of the two
hypotheses besides `FaceAverageStatement` of `Facet.inheritedAveraging_of_faceAverage`,
which derives Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées*, Lemma 5.5 (`Facet.InheritedAveragingStatement` of `FacetInherited`).
It says that for every `Y : Inherited t S W v₀ e P` the map `Y.C.eval t e` is bijective:
the real homomorphisms on the rational characters of the chart group are exactly the
evaluations of the transport-fixed central directions,
\(\operatorname{Hom}(X^*(G)_F,\mathbb R)\cong\mathfrak a_G\) in the coordinates of the chart.

The proof uses, of the hypotheses of the statement, only `t.Invariant e` and the fields
`Y.realizes`, `Y.levi` and `Y.height` of the inherited datum. The hypotheses on `N`, on
the rank and `t.Position v₀` are not used. The argument is written directly for the
objects of the Library; it follows the proof of `Langlands.Endoscopy.Weighted.leviHeightStatement`
in `LeviHeightProof` where it can.

## Setting

`C : Chart R P` has group \(G\) = `C.G`, connected reductive over the local field \(F\),
with separable closure \(K\) = `SeparableClosure F`. Its pinned torus \(T\) = `C.p.torus`
is a torus over \(F\), split over \(K\), with inclusion `C.p.inclusion` into \(G\) and a
maximal torus there. `C.L.weight` identifies \(D.X\) with the characters of \(T_K\), the
roots indexed by \(R\) going to the roots of the pinning. For a rational character
\(\chi\) of \(G\), `LeviHeight.restrict C.p C.L χ` \(\in D.X\) is its restriction to \(T\)
in these coordinates. Write \(\rho(\sigma)\) for the Galois action
`characterLattice.galoisRepresentation F K C.p.torus σ` on the characters of \(T_K\). For
\(a\in\) `t.flat e R`, the functional \(\varphi=e(a)\) on \(D.X_{\mathbb Q}\) vanishes on
the roots indexed by \(R\) and is invariant under every `t.weight τ`, and `C.eval t e a`
is \(\chi\mapsto\varphi(\mathrm{restrict}(\chi))\). Composition is written in
diagrammatic order, as in Lean.

## Auxiliary results

- `isAffineHom_torus`: \(T\) is affine over \(F\).
- `restrict_injective`: `LeviHeight.restrict C.p C.L` is injective. A split component
  \(A\to G\) (`splitComponentStatement`) factors through \(T\), because \(T\) is a maximal
  torus, and restriction of rational characters to it is injective
  (`characterRestriction`). The restriction to \(T\) is recovered from its coordinates by
  `LeviHeightProof.weight_restrict` and the injectivity of base change of characters.
- `restricts_refl`: a transport restricts to itself along \(R\subseteq R\).

## Surjectivity: `eval_surjective`

Let \(M\) = `Y.M.G` with inclusion `Y.i` into \(G\) = `Y.C.G`, and let \(y\) be a real
homomorphism on the rational characters of \(G\). By `Y.levi.character` the coordinates of
the restriction of \(\chi\) to the Levi chart are those of \(\chi\), so restriction
`characterRestrict Y.i` of rational characters to \(M\) is injective by
`restrict_injective`. Since \(\mathbb R\) is divisible, it is an injective
\(\mathbb Z\)-module (`Module.Baer.of_divisible`), and \(y\) extends to \(y'\) on the
rational characters of \(M\) with \(y'\circ\) `characterRestrict Y.i` \(=y\). The
bijectivity `Y.height` of `Y.M.eval t e` gives \(a\in\) `t.flat e S` with
`Y.M.eval t e a` \(=y'\). The orthogonal projection of \(a\) onto `t.flat e R` is the
preimage: by `Chart.eval_projection` (with `t.Invariant e` and `restricts_refl t`) its
value at \(\chi\) is \(e(a)\) at the coordinates of the restriction of \(\chi\), which by
`Y.levi.character` is \(y'(\chi|_M)=y(\chi)\).

## Injectivity

Injectivity holds for every chart `C` with `C.Realizes t`. Let \(S_0\to T\) be the
largest split subtorus (`exists_largestSplitSubtorus`) and \(s_K\) its base change to
\(K\).

- `functional_eq_zero`: a functional \(\varphi\) on \(D.X_{\mathbb Q}\) that vanishes on
  the roots indexed by \(R\), on every `LeviHeight.restrict C.p C.L χ`, and on every
  \(z\) whose weight restricts trivially to \(S_{0,K}\), is zero. Let \(R_0\) be the
  roots indexed by \(R\) together with the restrictions of a finite generating set of
  the rational characters of \(G\), and \(r_K(x)=s_K\gg\) `C.L.weight x`. A cocharacter
  of \(S_{0,K}\) orthogonal to \(r_K(R_0)\) comes from a cocharacter \(\nu\) of \(S_0\)
  (`IsSplitTorus.cocharacterLattice_baseChange_bijective`). It pairs trivially with the
  roots, so its image is central (`LeviHeightProof.isCentral_of_pairing_root`), and with
  all rational characters, so \(\nu=0\) (`LeviHeightProof.cocharacter_eq_zero`, through
  the split component). By the annihilator criterion
  `IsSplitTorus.toRat_mem_ratSpan_iff_annihilator` for \(S_{0,K}\), every
  \(r_K(x)\) lies rationally in the span of \(r_K(R_0)\). Hence every \(x\) lies
  rationally in the span of \(R_0\) plus the kernel of \(\mathbb Q\otimes r_K\). That
  kernel is \(\mathbb Q\otimes\ker r_K\), by flatness of \(\mathbb Q\) over
  \(\mathbb Z\) (`Module.Flat.ker_lTensor_eq`). \(\varphi\) vanishes on both pieces, so
  it vanishes on all of \(D.X\) and is zero (`LeviHeightProof.eq_zero_of_ratMap`).
- `eq_zero_of_pinnedInvariant`: if \(\varphi\) is invariant under
  \(x\mapsto\) `C.L.weight.symm` \((\rho(\sigma)(\)`C.L.weight x`\())\) for all
  \(\sigma\), then \(\varphi(z)=0\) for every \(z\) whose weight \(w\) restricts
  trivially to \(S_{0,K}\). The Galois action on the characters of \(T\) is smooth
  (`multiplicativeTypeAbsoluteCharacterSmooth`), so it factors through
  \(\operatorname{Gal}(E/F)\) for a finite Galois extension \(E\)
  (`discreteGaloisFiniteFactorization`). The orbit sum
  \(\bar w=\sum_{c}c\cdot w\) over \(\operatorname{Gal}(E/F)\) is Galois-fixed, and it
  restricts trivially to \(S_{0,K}\) because each translate does
  (`characterLattice.galoisRepresentation_naturality`). So \(\bar w=0\)
  (`IsLargestSplitSubtorus.galoisFixed_character_eq_zero`). By invariance,
  \(0=\varphi(\bar w)=|\operatorname{Gal}(E/F)|\,\varphi(z)\).
- `conjugate_inclusion`: the \(\sigma\)-conjugate of the image in \(G(K)\) of a point
  \(h\) of \(T(K)\) is the image of
  `EquivariantCharacterValueDescent.inverseConjugate F K C.p.torus σ⁻¹ h`.
- `characterValue_central`: let \(\tau\) be realized by \(\sigma^{-1}\), and let \(h\)
  be a point of \(T(K)\) whose image commutes with all of \(G(K)\). Then
  \(\chi(h)=\rho(\sigma)(\chi')(h)\) for the weights \(\chi\) of \(x\) and \(\chi'\) of
  `t.weight τ x`. For central points `C.point h` is the image of \(h\), since conjugation
  by `C.g` is trivial. Let \(h_1\) = `inverseConjugate σ h`. By `conjugate_inclusion` the
  \(\sigma^{-1}\)-conjugate of the image of \(h\) is the image of \(h_1\), which is again
  central. `C.Realizes t` gives \(h'\) with
  \(\sigma^{-1}\cdot\) `C.point h` \(=\) `C.point h'` and
  \(\sigma^{-1}(\chi(h))=\chi'(h')\). `WeightImage.point_injective` gives \(h'=h_1\),
  and `EquivariantCharacterValueDescent.characterValue_inverseConjugate` turns \(\chi'(h_1)\) into
  \(\sigma^{-1}(\rho(\sigma)(\chi')(h))\).
- `pinned_invariant`: if `C.Realizes t` and \(\varphi\) vanishes on the roots indexed by
  \(R\) and is fixed by the transport, then \(\varphi\) is invariant under the pinned
  Galois action, as in `eq_zero_of_pinnedInvariant`. Choose \(\tau\) realized by
  \(\sigma^{-1}\) (`WeightImage.exists_realizedBy`). For every \(y\), the difference of
  the weight of \(y\) and \(\rho(\sigma)\) of the weight of `t.weight τ y` lies
  rationally in the span of the roots. To see this, take a cocharacter \(\nu\) of
  \(T_K\) orthogonal to the roots; its image is central (`rootAnnihilatorCentrality`).
  For a unit \(v\in K^\times\) of infinite order (`WeightImage.exists_unit_zpow_eq_one`),
  the point \(\nu(v)\) is central, and `characterValue_central` together with
  `CoordinateWeights.characterValue_cocharacter` gives equal powers of \(v\). So the two
  weights pair equally with \(\nu\), and the annihilator criterion for \(T_K\) applies.
  The functional \(\varphi\), carried to the characters of \(T_K\), kills the rational
  root span. Applying this to \(y=\) `(t.weight τ).symm x` and using that \(\varphi\) is
  fixed by `t.weight τ` gives the invariance at \(x\).
- `eval_injective`: if `C.eval t e v` \(=0\), then \(\varphi=e(v)\) vanishes on the
  restricted characters. It vanishes on the roots because \(v\) lies in the geometric
  flat, and it is fixed by the transport because \(v\) lies in `t.flat e R`. By
  `pinned_invariant` and `eq_zero_of_pinnedInvariant` it vanishes on the kernel of
  restriction to \(S_{0,K}\), so \(\varphi=0\) by `functional_eq_zero`, and \(v=0\).

## The statement

`chartHeightStatement` combines `ChartHeight.eval_injective Y.C Y.realizes` and
`ChartHeight.eval_surjective he Y`, where `he : t.Invariant e`.
