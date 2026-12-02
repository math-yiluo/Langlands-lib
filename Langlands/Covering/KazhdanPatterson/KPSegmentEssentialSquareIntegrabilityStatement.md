# Essential square-integrability of a segment cosocle

`KPSegmentEssentialSquareIntegrabilityStatement` states the last
assertion of Kaplan, Lapid and Zou, Proposition 7.2, that the
segment cosocle \(L(\Delta)_\omega\) is essentially square-integrable.

## Hypotheses

The field \(F\) has instances `Field`, `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`. The
quantifiers use one universe. Take \(n\geq 1\) with `[NeZero n]`,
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

The parameter-\(c\) cocycle agrees with the description in §4.1.
`steinbergKPCocycle_equiv` compares the extension of `K s` to
that of `kpPullbackCocycle (steinbergPushoutCocycle (hc s) (ψ s)) H 0`,
the determinant-corrected pullback of Banks, Levy and Sepanski,
§3, using the Steinberg symbol \(H^{-1}\).
`powerBruhatKPCocycle_apply` gives the cocycle after the twist by
`c`. The open local splittings `D s` correspond to those of
Kazhdan and Patterson, Proposition 0.1.2 and p. 43.

The input \(\Delta=[a,b]_\rho\) is a `KPCuspidalSegment`.
Its base \(\rho\) is an irreducible genuine smooth
representation of positive rank \(r_0\) satisfying
`IsKPQuasicuspidal`, the vanishing of the normalized Jacquet
modules at proper standard parabolics. Its real step satisfies
`IsKPReducibilityExponent`, the positivity and reducibility
criterion for the product of \(\rho,\rho\nu^t\) at the two
opposite values of \(t\), when a product is supplied.
Let \(r=r_0(b-a+1)\), and let \(\widetilde G_r\) be the
extension of `G r`. The statement takes any Haar measure \(\mu\)
on the Borel space \(\widetilde G_r/Z(\widetilde G_r)\) for
the topology from `D r`, any character \(\omega\) of
\(Z(\widetilde G_r)\), and any genuine smooth representation
\(L\) of \(\widetilde G_r\) with `IsKPSegmentHead` for
\((\Delta,\omega)\). This predicate realizes the irreducible
cosocle of the normalized induction of a metaplectic tensor
product of the ascending segment factors for \(\omega\).

## Conclusion

The underlying smooth representation of \(L\) satisfies
`SmoothRep.IsEssentiallySquareIntegrableModuloCenter` for
\(\mu\). This means there is a character of \(\widetilde G_r\)
with open kernel such that the twist of \(L\) has a smooth
unitary scalar central character. For every vector and every
smooth-dual functional on the twist, the norm of the matrix
coefficient belongs to \(L^2(\mu)\) on the quotient.
Unitary scalar action makes that norm constant on the cosets
of the centre. This is the quotient used in the formal-degree
convention of §2.1. Rescaling Haar measure by a positive finite
constant preserves membership in \(L^2\), so the assertion
uses every Haar normalization on this quotient.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087.
See §2.1, p. 1044 (PDF p. 4), on the quotient by the centre,
§4.1, pp. 1061–1063 (PDF pp. 21–23), on the cocycle,
and §§5.2 and 5.4, pp. 1069–1070 (PDF pp. 29–30), on
the normalized product and cuspidality. The segment data are
in Proposition 6.10 and Definition 7.1, pp. 1081–1082
(PDF pp. 41–42). The assertion is at the end of Proposition 7.2,
p. 1082 (PDF p. 42). [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. reine angew. Math. 507 (1999), 131–163. The determinant-corrected
pullback is in §3, p. 146 (PDF p. 16).
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142. The open local splittings are in Proposition 0.1.2
and p. 43 (PDF pp. 9–10). [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
