# Contragredients in the multisegment classification

`KPMultisegmentContragredientStatement` states the contragredient
identities of Kaplan, Lapid and Zou, Theorem 7.5, for the socle
and cosocle classifications.

## Hypotheses

The field \(F\) has instances `Field`, `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`. The
quantifiers use one universe. Take \(n\geq 1\) with `[NeZero n]`,
`hζ : (primitiveRoots n F).Nonempty`, `hn : (n : F) ≠ 0`,
and `hA : ∀ a : rootsOfUnity n F, a ^ n = 1`. The pairing
`H : Fˣ →* Fˣ →* rootsOfUnity n F` equals
`KTheory.hilbertNormResiduePairing hζ` or its inverse, accounting
for the conventions for the \(n\)-th Hilbert symbol.

For each `s : ℕ`, `hc s` states centrality of the kernel of
`typeASteinbergProjection s F`, and
`ψ s : (typeASteinbergProjection s F).ker →* rootsOfUnity n F`
sends each `typeASteinbergDefect α x y` to `H⁻¹ x y`.
For `c : ℤ`, let `K s := steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`
and `G s := (K s).pointwiseMul (determinantTwist H c)`.
The family `D s : LocalSplitData (projection (G s))` supplies
open local splittings and the topological group structures.
The coefficient character is `ε : FaithfulCoefficientCharacter
(rootsOfUnity n F)`. The cocycle `G s` describes the cover
of parameter \(c\) by Lemma 4.1 and (4.3a). In the
determinant-corrected pullback of Banks, Levy and Sepanski,
§3, the Steinberg symbol is \(H^{-1}\). The equivalence of
that extension with the one given by `K s` is
`steinbergKPCocycle_equiv`, and the pointwise twist formula
is `powerBruhatKPCocycle_apply`. Kazhdan and Patterson,
Proposition 0.1.2 and p. 43, give the open local splittings
used for `D s`.

In degree `r : ℕ`, `KPMultisegmentContragredientAtRank` uses an
enumeration `d : KPMultisegmentOrdering … r` satisfying
`d.IsPrecedenceOrdered`. Each segment has a positive base rank
and an irreducible genuine base, with vanishing Jacquet modules
at proper standard parabolics and a positive reducibility
exponent as in `KPCuspidalSegment`. The ordering requires that
no earlier segment weakly precede a later one.

## Conclusions

There exists a permitted enumeration `d'` of the same degree
for the contragredient multisegment, with coefficient character
`ε.inverse`. The relation `d.multisegment.IsContragredient d'.multisegment`
compares multisets of supports, where each support on the
original side is first replaced by the one computed from
\([-b,-a]_{\rho^\vee}\).

For every such `d'` and `ω : Subgroup.center (G r).Extension →* ℂˣ`,
`d.IsCompatible ω` is equivalent to `d'.IsCompatible ω⁻¹`.
As in (4.7), compatibility tests the scalar action of the
cuspidal factors on the small scalar subgroup of the
ambient centre. Passing to the smooth dual inverts that action.

For every genuine smooth \(Z\) realizing
`d.IsZelevinskySocle ω Z`, the actual
`GenuineSmoothRep.contragredient` of \(Z\) realizes
`d'.IsZelevinskySocle ω⁻¹ Z.contragredient`. For every
genuine smooth \(L\) realizing `d.IsLanglandsHead ω L`,
its contragredient realizes
`d'.IsLanglandsHead ω⁻¹ L.contragredient`. These are the two
source formulas
\[
  Z(\mathfrak m)_\omega^\vee \simeq
    Z(\mathfrak m^\vee)_{\omega^{-1}},
  \qquad
  L(\mathfrak m)_\omega^\vee \simeq
    L(\mathfrak m^\vee)_{\omega^{-1}} .
\]
The realization predicates identify the irreducible socle or
cosocle of the appropriate product, and so express these
formulas for actual representation objects. The source duals
have the inverse genuine coefficient action as well as the
inverse central character. Degree zero uses the empty
enumeration and the dual of the genuine line.

The existence of a permitted enumeration on the dual side
uses the source construction of the dual segment and the
reversal of weak precedence under \([a,b]_\rho\mapsto[-b,-a]_{\rho^\vee}\).
Taking duals reverses the endpoint comparisons and inverts
the finite determinant twist in weak equivalence. Reversing
the order of the dual segments thus gives a permitted enumeration.
Proposition 5.2(2) gives the underlying duality of normalized
products, and Proposition 7.2 gives the duality for the
individual segment representations.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087.
See §4.1, pp. 1061–1063 (PDF pp. 21–23), Remark 4.8 and (4.7),
p. 1065 (PDF p. 25), Proposition 5.2(2), p. 1069 (PDF p. 29),
Definitions 7.1 and 7.3 and Proposition 7.2, pp. 1082–1083
(PDF pp. 42–43), and the dual multisegment and Theorem 7.5,
pp. 1083–1084 (PDF pp. 43–44). [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. reine angew. Math. 507 (1999), 131–163. The determinant-corrected
pullback is in §3, p. 146 (PDF p. 16).
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142. The open local splittings are in Proposition 0.1.2
and p. 43 (PDF pp. 9–10). [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
