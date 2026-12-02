# Contragredients of the representations of a segment

`KPSegmentContragredientStatement` states the three contragredient
identities of Kaplan, Lapid and Zou, Proposition 7.2. It also
asserts that the dual presentation of a cuspidal segment is a
cuspidal segment for the inverse coefficient character.

## Hypotheses

The field \(F\) has instances `Field`, `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`. The quantifiers
use one universe. Take \(n\geq 1\) with `[NeZero n]` and
`hζ : (primitiveRoots n F).Nonempty`, `hn : (n : F) ≠ 0`,
and `hA : ∀ a : rootsOfUnity n F, a ^ n = 1`. The pairing
`H : Fˣ →* Fˣ →* rootsOfUnity n F` equals
`KTheory.hilbertNormResiduePairing hζ` or its inverse, allowing
the two conventions for the \(n\)-th Hilbert symbol.

For each `s : ℕ`, let `hc s` state centrality of the kernel of
`typeASteinbergProjection s F` and let
`ψ s : (typeASteinbergProjection s F).ker →* rootsOfUnity n F`
send every `typeASteinbergDefect α x y` to `H⁻¹ x y`.
For `c : ℤ`, put `K s := steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`
and `G s := (K s).pointwiseMul (determinantTwist H c)`.
The family `D s : LocalSplitData (projection (G s))` supplies
open local splittings and the corresponding topological group
structures. The coefficient character is
`ε : FaithfulCoefficientCharacter (rootsOfUnity n F)`.

The extension of `K s` is compared by `steinbergKPCocycle_equiv`
to the extension of
`kpPullbackCocycle (steinbergPushoutCocycle (hc s) (ψ s)) H 0`.
This is the determinant-corrected pullback of Banks, Levy and
Sepanski, §3, using the Steinberg symbol \(H^{-1}\).
The formula `powerBruhatKPCocycle_apply` gives the
parameter-\(c\) cocycle after twisting by `determinantTwist H c`,
as in §4.1 of Kaplan, Lapid and Zou. Kazhdan and Patterson,
Proposition 0.1.2 and p. 43, give the open splittings used
for `D s`.

The input \(\Delta=[a,b]_\rho\) is a `KPCuspidalSegment`.
Its base \(\rho\) is an irreducible genuine smooth
representation in positive rank \(r_0\) satisfying
`IsKPQuasicuspidal`, the vanishing of the normalized Jacquet
modules at proper standard parabolics. Its real step satisfies
`IsKPReducibilityExponent`, the positivity and reducibility
criterion for the product of \(\rho,\rho\nu^t\) at its two
opposite values of \(t\), when a product is supplied. The shape
`B = Δ.val.shape` has \(b-a+1\) blocks of size \(r_0\).
The dual presentation \(\Delta^\vee=[-b,-a]_{\rho^\vee}\)
is `Δ.val.contragredient` and has the same degree \(r\) and
the same shape.

## Conclusions

`KPSegmentContragredientFormulas` first gives a cuspidal
segment witness with underlying presentation \(\Delta^\vee\).
Its coefficient character is `ε.inverse`. This asserts
irreducibility and quasicuspidality of \(\rho^\vee\), and
retains the original positive reducibility exponent.

For every character \(\omega\) of the centre of the extension
of `G r`, supply a `NormalizedTwoCocycle.MapData` comparison
`m` from the `blockLeviCocycle` for `B`, `K`, `H` and `c`
to `G r` along the block embedding and the identity on the
coefficients. Supply a genuine smooth representation \(\tau\)
of the covered Levi satisfying `IsGenuineMetaplecticTensorProduct`
for `m`, \(\omega\), and the ordered ascending factors of
\(\Delta\). The conclusion gives a genuine smooth representation
\(\tau^\vee_{\rm prod}\) of the covered Levi satisfying the
same tensor predicate for `m`, the descending factors of
\(\Delta^\vee\), coefficient character \(\epsilon^{-1}\)
and central character \(\omega^{-1}\). The smooth
contragredient of `kpNormalizedInduction` of \(\tau\)
is isomorphic to the normalized induction of this witness.
In the notation of Proposition 7.2, this is
\[
  \Pi(\Delta)_\omega^\vee \simeq
      \overleftarrow{\Pi}(\Delta^\vee)_{\omega^{-1}} .
\]

For every genuine smooth \(Z\) realizing `IsKPSegmentSocle`
for \((\Delta,\omega)\), the actual
`GenuineSmoothRep.contragredient` of \(Z\) realizes the
same predicate for \((\Delta^\vee,\omega^{-1})\) with the
inverse coefficient character. The statement also gives this
implication for `IsKPSegmentHead` and a genuine smooth \(L\).
These express
\[
  Z(\Delta)_\omega^\vee \simeq Z(\Delta^\vee)_{\omega^{-1}},
  \qquad
  L(\Delta)_\omega^\vee \simeq L(\Delta^\vee)_{\omega^{-1}} .
\]

Each ascending factor \(\rho\nu_\rho^{a+i}\) has dual
\(\rho^\vee\nu_\rho^{-a-i}\) at position \(i\) of the
descending family of \(\Delta^\vee\). Proposition 5.2(2)
therefore gives the induced identity using the same ordered
size shape. It also gives preservation of the reducibility
criterion at the opposite exponents when taking duals of
admissible products. Casselman's pairing for Jacquet modules of
opposite parabolics, used in the proof of Proposition 5.2(6),
gives preservation of quasicuspidality. These are the dual
cuspidal data implicit in Definition 7.1.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087.
See §4.1, pp. 1061–1063 (PDF pp. 21–23), (4.8), p. 1066
(PDF p. 26), Proposition 5.2(2), (3) and (6), p. 1069
(PDF p. 29), and §5.4, p. 1070 (PDF p. 30).
The exponent is in Proposition 6.10 and its sequel,
pp. 1081–1082 (PDF pp. 41–42). The segment dual and formulas
are in Definition 7.1 and Proposition 7.2, p. 1082 (PDF p. 42).
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. reine angew. Math. 507 (1999), 131–163. The determinant-corrected
pullback is in §3, p. 146 (PDF p. 16).
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142. The open local splittings are in Proposition 0.1.2
and p. 43 (PDF pp. 9–10). [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
