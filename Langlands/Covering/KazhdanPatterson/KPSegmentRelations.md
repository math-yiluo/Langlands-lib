# Weak equivalence and linking of cuspidal segments

`KPSegmentRelations` gives the relations of Kaplan, Lapid and Zou,
Definition 7.3 and §7.1. A segment is compared through its set
of member classes. The weak equivalence and precedence relations
can therefore use different presentations of the same set.

## Segments and their members

Let \(F\) have instances `Field`, `ValuativeRel`, `TopologicalSpace`
and `IsNonarchimedeanLocalField`. For a commutative coefficient group
`A`, take a family \(\sigma_r\) of central cocycles on
\(\mathrm{GL}_r(F)\) with coefficients in `A`. Each `D r` supplies
`LocalSplitData` for `projection (σ r)`. The genuine representations
use a common `ε : FaithfulCoefficientCharacter A`.
With the topology from `D r`, the representations
on the extension of `σ r` have spaces in the carrier universe `uV`.

`KPSegment.support` takes a `KPSegment σ D ε` and sends it to the set
of pairs \((r_0,[\rho\nu^{s(a+i)}])\) for \(0\le i<\Delta.\mathrm{length}\),
where \(r_0=\Delta.\mathrm{rank}\), \(\rho=\Delta.\mathrm{base}\),
\(s=\Delta.\mathrm{exponent}\) and \(a=\Delta.\mathrm{start}\).
The set is `Set.range` on `Fin Δ.length`. In the fibre of rank \(r_0\),
`SmoothRep.isoClass` takes the class of the underlying smooth
representation of `Δ.member i`. The genuine category is a full
subcategory, so its isomorphisms are exactly the smooth
isomorphisms between its objects. The rank tag puts the classes for
all ranks in a single type.

For the relations, take \(n\in\mathbb N\) with `hn : (n : F) ≠ 0`,
`hA : ∀ a : rootsOfUnity n F, a ^ n = 1`, and let `A` be
`rootsOfUnity n F`. Use cocycles
`σ r := (K r).pointwiseMul (determinantTwist H c)` for a family `K`
of central cocycles, a pairing `H : Fˣ →* Fˣ →* rootsOfUnity n F`,
and `c : ℤ`. `KPCuspidalSegment hn hA K H c D ε` is the subtype
of presentations for this family whose base is irreducible and
whose base and step satisfy `IsKPQuasicuspidal` and
`IsKPReducibilityExponent`, respectively. The former says the
coinvariants under the canonically lifted unipotent radical of
each proper standard parabolic vanish. The latter requires a
positive step \(s\) and the reducibility criterion of Proposition
6.10(2) at \(\pm s\) for each supplied tensor product witness.
These are the data of Definition 7.1, with the exponent
characterized as at the end of Proposition 7.2.

`KPCuspidalSegment.interval` retains the base and exponent and
takes a new integer start \(a\) and positive number of positions
\(m\), giving the interval \([a,a+m-1]_\rho\) on the same line.

## Relations

- `KPCuspidalSegment.IsWeaklyEquivalent` asks for presentations
  \(\delta_1,\delta_2\) of the two sets of classes whose starts and
  lengths agree. Their base ranks agree, and after transport
  through that equality the bases satisfy `IsKPWeaklyEquivalent`.
  This is the determinant twist by a character of \(F^\times\)
  of order dividing \(n\), up to isomorphism, from Definition 4.2.
  Common start and length give the common integer endpoints of
  Definition 7.3.
- `KPCuspidalSegment.IsLinked` asks that neither support be included
  in the other and that their union be the support of a
  `KPCuspidalSegment`.
- `KPCuspidalSegment.Precedes` requires linking and presentations
  \([a_1,b_1]_\rho\) and \([a_2,b_2]_\rho\) on the same cuspidal
  line with \(a_1<a_2\), \(b_1<b_2\), and \(a_2\le b_1+1\).
  Lean expresses the latter comparisons using \(b_i+1=a_i+m_i\)
  for lengths \(m_i\). The second interval is formed by `interval`
  from the first presentation, so both use the same \(\rho\) and
  exponent. Agreement with the two original segments is tested
  by equality of supports.
- `KPCuspidalSegment.IsWeaklyLinked` and
  `KPCuspidalSegment.WeaklyPrecedes` allow a replacement of the
  first segment by a weakly equivalent one and then test linking
  or precedence. `WeaklyPrecedes.isWeaklyLinked` proves the direct
  implication by retaining the replacement and taking the linking
  component of its precedence.

## Specialization to the Kazhdan–Patterson covers

The definitions take supplied cocycles and splittings. For the covers
in §4.1 of Kaplan, Lapid and Zou, take `hζ : (primitiveRoots n F).Nonempty`
and choose `H` as the \(n\)-th Hilbert symbol in the source convention,
given by the Hilbert norm-residue pairing or its inverse according
to normalization. In rank \(r\), take
`K r := steinbergKPCocycle (hc r) (ψ r) n hn hA H 0`. Here `hc r`
is centrality of the kernel of `typeASteinbergProjection r F`,
and `ψ r` sends the Steinberg defect `typeASteinbergDefect α x y`
to `H⁻¹ x y`. Its extension is compared by
`steinbergKPCocycle_equiv` with that of
`kpPullbackCocycle (steinbergPushoutCocycle (hc r) (ψ r)) H 0`.
The latter is the determinant-corrected pullback for Steinberg
symbol \(H^{-1}\) in Banks, Levy and Sepanski, §3. Multiplication by
`determinantTwist H c` gives the parameter-\(c\) cocycle by
`powerBruhatKPCocycle_apply`. The open local splittings `D r`
are inputs, as in the local construction of Kazhdan and Patterson,
Proposition 0.1.2 and p. 43.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087. The covers and
weak equivalence of representations are in §4.1, Lemma 4.1 and
Definition 4.2, pp. 1061–1063 (PDF pp. 21–23). The Jacquet functor
and cuspidality are in §§5.1 and 5.4, pp. 1067–1068 and 1070
(PDF pp. 27–28 and 30). The exponent is in Proposition 6.10
and its sequel, pp. 1081–1082 (PDF pp. 41–42).
The segment and the relations are in Definition 7.1,
Definition 7.3 and the paragraphs after it, pp. 1082–1083
(PDF pp. 42–43). [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. Reine Angew. Math. 507 (1999), 131–163. The determinant-corrected
pullback is in §3, p. 146 (PDF p. 16).
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142. The open local splittings are in Proposition 0.1.2
and p. 43 (PDF pp. 9–10). [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
