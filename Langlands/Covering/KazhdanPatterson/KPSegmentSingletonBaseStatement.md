# A one-member segment inside a segment of length two or three

This file states one proposition and does not prove it.
`KPSegmentSingletonBaseStatement` says that, for the Kazhdan–Patterson covers with parameter
\(c\), a segment \(\Delta_2\) with one member commutes with a segment \(\Delta_1\) in the sense of
`KPSegmentsCommute` when the member of \(\Delta_2\) is weakly equivalent to a member of
\(\Delta_1\) and either \(\Delta_1\) has two members, or \(\Delta_1\) has three members and the
member of \(\Delta_2\) is weakly equivalent to the middle one. Up to a shift of the base, these
are the configurations
\[
\Delta_1=[0,1]_\rho,\ \Delta_2\sim[0,0]_\rho\ \text{or}\ [1,1]_\rho;
\qquad
\Delta_1=[-1,1]_\rho,\ \Delta_2\sim[0,0]_\rho ,
\]
which are base cases of the induction of Lapid and Mínguez, Lemma A.7, as used by Kaplan, Lapid
and Zou for the unlinked case of their Proposition 7.4. The proposition is internal to the proof
of Proposition 7.4: it is the special case of the unlinked half of that proposition for these
configurations. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## The statement

The family of covers is the one of `KPTwoSegmentProductStatement` and
`KPIrreducibleProductCommutationStatement`. For each \(s\), the cover of \(\mathrm{GL}_s(F)\) is
the extension of `(steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
(determinantTwist H c)`, the Steinberg cocycle of parameter zero twisted by the determinant twist
with parameter \(c\); `H` is the Hilbert norm-residue pairing or its inverse, `ψ s` sends the
Steinberg defect `typeASteinbergDefect α x y` to `H⁻¹ x y`, `D s` gives the cover the topology
of a local split extension, and `ε` is a faithful character of `rootsOfUnity n F`.

The data are two cuspidal segments `Δ₁ Δ₂ : KPCuspidalSegment …` (module `KPSegmentRelations`:
a presentation \([a,b]_\rho\) whose base \(\rho\) is irreducible and quasicuspidal and whose real
number is the reducibility exponent of \(\rho\)) and a block index `i : Fin Δ₁.val.shape.length`
of the uniform block shape of `Δ₁`, whose number of blocks is the number `Δ₁.val.length` of
members of `Δ₁`. The hypotheses are:

- `Δ₂.val.length = 1`: `Δ₂` has one member;
- `Δ₂.memberWeakClass 0 = Δ₁.memberWeakClass i`: the member of `Δ₂` and the member
  \(\rho\nu_\rho^{a+i}\) of `Δ₁` at offset `i` have the same weak equivalence class
  (`KPCuspidalSegment.memberWeakClass`, module `KPWeakClassScalarValues`), where
  \(\nu_\rho=\nu^{s_\rho}\) with \(s_\rho\) the reducibility exponent;
- `Δ₁.val.length = 2 ∨ (Δ₁.val.length = 3 ∧ i.val = 1)`.

The conclusion is `KPSegmentsCommute … Δ₁ Δ₂` (module `KPSegmentCommutation`): for all
representations \(Z_1=Z(\Delta_1)_{\omega_1}\) and \(Z_2=Z(\Delta_2)_{\omega_2}\)
(`IsKPSegmentSocle`), every \(N\) equal to both degree sums, every central character \(\omega\)
of the cover of \(\mathrm{GL}_N(F)\), and all normalized inductions \(P_{12}\) and \(P_{21}\) of
metaplectic tensor products of \((Z_1,Z_2)\) and of \((Z_2,Z_1)\) with central character
\(\omega\) (`IsKPInducedProduct` along `BlockShape.ofPair`), the representations \(P_{12}\) and
\(P_{21}\) are irreducible and isomorphic.

## Relation to the source

Kaplan, Lapid and Zou, Proposition 7.4 (p. 1083), says that \((Z(\Delta_1)\times
Z(\Delta_2))_\omega\) is irreducible when \(\Delta_1\) and \(\Delta_2\) are not weakly linked.
The configurations above are not weakly linked. Write \(\Delta_1=[a,b]_\rho\). The member of
\(\Delta_2\) is weakly equivalent to \(\rho\nu_\rho^{a+i}\) with \(a\le a+i\le b\), and a weak
equivalence does not change the absolute value of the central character, so it is weakly
equivalent neither to \(\rho\nu_\rho^{a-1}\) nor to \(\rho\nu_\rho^{b+1}\). Hence for every
segment \(\Delta_1'\) weakly equivalent to \(\Delta_1\) either the support of \(\Delta_2\) lies in
that of \(\Delta_1'\), or the union of the two supports is not a segment; the same holds when
\(\Delta_2\) is replaced by a weakly equivalent segment. Applied in both orders, Proposition 7.4 gives the irreducibility
of \(P_{12}\) and \(P_{21}\); their isomorphism is the two-factor consequence of Proposition
5.2(5) (`KPIrreducibleProductCommutationStatement`, proved in the Library).

For the unlinked case Kaplan, Lapid and Zou refer to Lapid and Mínguez, Lemma A.7, proved by
induction on \(\deg\Delta_1+\deg\Delta_2\), and they single out the irreducibility of
\((Z([0,1]_\rho)\times\rho)_\omega\) and \((Z([0,1]_\rho)\times\rho\nu_\rho)_{\omega'}\) as a
special case treated separately, as in Lapid and Mínguez, Lemma A.6. That is the case where
\(\Delta_1\) has two members. In it the member of \(\Delta_2\) is only required to be weakly
equivalent to \(\rho\) or to \(\rho\nu_\rho\). A metaplectic tensor product (§4.2) with a given
central character stays one when its factors are replaced by weakly equivalent ones
(`IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences` in the Library), so the products
are those of the source. The case where \(\Delta_1\) has three members and \(\Delta_2\) sits at
the middle one is the case \(\Delta_1=[-1,1]_\rho\), \(\Delta_2=[0,0]_\rho\) treated in the proof
of Lemma A.7: \(Z(\Delta_1)\times\rho\) embeds in \(\rho\nu_\rho^{-1}\times(Z([0,1]_\rho)\times
\rho)\), and by Lemma A.6 and Frobenius reciprocity both its socle and its cosocle have
\(\rho\nu_\rho^{-1}\otimes\rho\otimes\rho\otimes\rho\nu_\rho\) with multiplicity two in their
Jacquet modules, which is its multiplicity in the Jacquet module of \(Z(\Delta_1)\times\rho\).

The other configurations of a one-member segment inside a longer segment are reached from these
by removing an end member of the longer segment, as in the induction step of Lemma A.7
(modules `KPSegmentPeelStep` and `KPSegmentCommutation`).

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of
  metaplectic covers of the general linear group over a non-archimedean local field*,
  Representation Theory 27 (2023), 1041–1087: weak equivalence, Definition 4.2 (p. 1063);
  metaplectic tensor products, §4; Proposition 5.2(5) and its consequence (pp. 1069–1070);
  Proposition 6.10(2) (\(\nu_\rho=\nu^{s_\rho}\)); segments and weak linking, Definition 7.1,
  Definition 7.3 and the paragraph after it (pp. 1082–1083); Proposition 7.4 and the paragraph
  after it (p. 1083). [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general linear group
  over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), 2347–2400, Appendix A:
  Lemma A.6 and the case \(\Delta_1=[-1,1]_\rho\), \(\Delta_2=[0,0]_\rho\) of the proof of
  Lemma A.7.
