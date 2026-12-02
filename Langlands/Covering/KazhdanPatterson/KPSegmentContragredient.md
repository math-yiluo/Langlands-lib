# Contragredient segments and multisegments

`KPSegment.contragredient` constructs the presentation
\([-b,-a]_{\rho^\vee}\) from \([a,b]_\rho\), following
Kaplan, Lapid and Zou, Definition 7.1. The input field has
instances `Field`, `ValuativeRel`, `TopologicalSpace` and
`IsNonarchimedeanLocalField`. The segment uses `A` a commutative
coefficient group, central cocycles `σ s` on \(\mathrm{GL}_s(F)\)
with coefficients in `A`, and `D s : LocalSplitData (projection (σ s))`.
The base is a genuine smooth representation in positive rank
with faithful coefficient character `ε`. Its presentation
specifies a real step, an integer start \(a\) and a positive
length \(\ell=b-a+1\).

The dual presentation retains the rank, length and step. Its
base is `GenuineSmoothRep.contragredient` of the original base
with the topological group structure from `D`. Its coefficient
character is `ε.inverse`. Its start is \(1-a-\ell=-b\), giving
last endpoint \(-a\). This is the reversed order of the duals
of the original twists, using the inverse of the real twist
on the smooth dual. The degree is unchanged by the definition.
The presentation is of type `KPSegment`, which holds the
representation and the twist data.

`KPMultisegment.IsContragredient` interprets the multiset
\(\mathfrak m^\vee\) of §7.2. Here `A = rootsOfUnity n F`,
`hn : (n : F) ≠ 0`, `hA : ∀ a : rootsOfUnity n F, a ^ n = 1`,
and the cocycles are `σ s := (K s).pointwiseMul (determinantTwist H c)`
for central cocycles `K`, pairing `H : Fˣ →* Fˣ →* rootsOfUnity n F`
and integer `c`. The multisegments use these same groups and
splittings with coefficient characters \(\epsilon\) and
\(\epsilon^{-1}\), respectively. They are multisets of
`KPCuspidalSegment` presentations, whose irreducible bases and
steps satisfy `IsKPQuasicuspidal` and `IsKPReducibilityExponent`.
The relation compares the multiset of supports of the second
multisegment to the multiset of supports of the computed
contragredient presentations of the first. The supports consist
of smooth isomorphism classes tagged by rank. Taking their
multisets retains the multiplicity of each segment.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087. The
duality conventions and formulas are in §2.1, p. 1044 (PDF p. 4),
§4.1, p. 1063 (PDF p. 23), Proposition 5.2(2), p. 1069 (PDF p. 29),
Definition 7.1 and Proposition 7.2, p. 1082 (PDF p. 42), and
§7.2 and Theorem 7.5, pp. 1083–1084 (PDF pp. 43–44).
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
