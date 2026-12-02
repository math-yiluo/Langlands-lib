# Multisegments of genuine cuspidal representations

`KPMultisegment` presents the multisegments of Kaplan, Lapid and Zou,
§7.2, as multisets of `KPCuspidalSegment` presentations. The empty
multiset has degree zero. Each repeated segment contributes its degree
with its multiplicity.

## Input family

The field \(F\) has instances `Field`, `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`. The parameters are
`n : ℕ`, `hn : (n : F) ≠ 0`,
`hA : ∀ a : rootsOfUnity n F, a ^ n = 1`, a family `K` of
`rootsOfUnity n F`-valued central cocycles on the groups
\(\mathrm{GL}_s(F)\), a pairing `H : Fˣ →* Fˣ →* rootsOfUnity n F`,
and `c : ℤ`. Put `G s := (K s).pointwiseMul (determinantTwist H c)`.
The family `D s : LocalSplitData (projection (G s))` supplies the
open local splittings and the cover topologies. The genuine smooth
representations use a common `ε : FaithfulCoefficientCharacter
(rootsOfUnity n F)`. The field and coefficient universe is `u` and
the representation carrier universe is `v`.

A `KPCuspidalSegment` has a positive base rank \(r_0\) and an
irreducible genuine smooth base \(\rho\) on the cover given by
`G r₀`. Its base satisfies `IsKPQuasicuspidal`, the vanishing of the
Jacquet module for every proper standard parabolic. Its step
satisfies `IsKPReducibilityExponent`, the positivity and reducibility
criterion for normalized products of \(\rho,\rho\nu^t\) at the two
opposite values of \(t\) in Proposition 6.10 and §7.1. The segment
has integer endpoints \(a\le b\), encoded by its start and positive
length, and degree \(r_0(b-a+1)\).

For the source's covers take `hζ : (primitiveRoots n F).Nonempty`
and `H` the \(n\)-th Hilbert symbol in the source convention,
given by the Hilbert norm-residue pairing or its inverse according
to normalization. With `hc s` the centrality of the kernel of
`typeASteinbergProjection s F` and `ψ s` a character of this
kernel sending `typeASteinbergDefect α x y` to `H⁻¹ x y`, take
`K s := steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`.
`steinbergKPCocycle_equiv` compares its extension with that of
`kpPullbackCocycle (steinbergPushoutCocycle (hc s) (ψ s)) H 0`.
This is the determinant-corrected pullback of Banks, Levy and
Sepanski, §3, for the Steinberg symbol \(H^{-1}\).
The `powerBruhatKPCocycle_apply` formula gives the parameter-\(c\)
cocycle after the determinant twist. Kazhdan and Patterson,
Proposition 0.1.2 and p. 43, give the open local splittings used
for `D s`.

## Equality and weak equivalence

`KPMultisegment.SameSegments` compares the multisets after sending
each presentation to `KPSegment.support`. The support consists of
member isomorphism classes tagged with their rank. Thus both the
set of classes in each segment and the number of occurrences of
that segment are part of the comparison. `IsWeaklyEquivalent`
uses `Multiset.Rel KPCuspidalSegment.IsWeaklyEquivalent`. The
occurrences can be matched one-to-one so that paired segments
admit presentations on a common interval with weakly equivalent
bases, as in Definition 7.3 and §7.2.

## Enumerations and block shapes

`KPMultisegmentOrdering r` records a finite indexed family of
segment presentations whose degrees sum to \(r\). Its `multisegment`
forgets the order via `List.ofFn` and the list-to-multiset map.
`multisegment_degree` identifies the sum over that multiset
with \(r\). `IsPrecedenceOrdered` requires that for every \(i<j\)
the segment in position \(i\) does not weakly precede the segment
in position \(j\), as in Theorem 7.5.

The `shape` has the ordered degrees of the segments as its positive
block sizes. The `cuspidalShape` refines each block into the ranks of
its members. The inverse of `finSigmaFinEquiv` sends a flat position
to the pair of its segment index and the ascending position in that
segment. Summing the ranks over these pairs first counts the members
of each segment and then sums the segment degrees. `cuspidalFactors`
assigns the actual twisted representation at each such position.
This refined family exposes the underlying cuspidal blocks for the
central character condition (4.7). The file gives the enumeration
condition and the families on which to apply it.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087. See §4.1 on the
covers, pp. 1061–1063 (PDF pp. 21–23), Remark 4.8 and (4.7),
p. 1065 (PDF p. 25), §5.4 on cuspidality, p. 1070 (PDF p. 30),
and Proposition 6.10 and §7, pp. 1081–1084 (PDF pp. 41–44).
The multisegment definitions are on p. 1083 and the enumeration
condition is on p. 1084. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. reine angew. Math. 507 (1999), 131–163. The determinant-corrected
pullback is in §3, p. 146 (PDF p. 16).
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142. The open local splittings are in Proposition 0.1.2
and p. 43 (PDF pp. 9–10). [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
