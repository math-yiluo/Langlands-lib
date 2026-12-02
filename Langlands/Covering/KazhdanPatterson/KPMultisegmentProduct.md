# Ordered products in the multisegment classification

The module gives predicates for the compatible central character,
the products \(\zeta(\mathfrak m)_\omega\) and
\(\lambda(\mathfrak m)_\omega\), and their irreducible socle and
cosocle \(Z(\mathfrak m)_\omega\) and \(L(\mathfrak m)_\omega\).
These are the objects in Kaplan, Lapid and Zou, Theorem 7.5.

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
(rootsOfUnity n F)`. The definitions use one universe for the field,
coefficients and representation spaces. Write \(\widetilde G_s\)
for the extension of `G s`.

The input enumeration `d : KPMultisegmentOrdering … r` has total
degree \(r\). Each segment has an irreducible genuine base in
positive rank whose normalized Jacquet modules at proper standard
parabolics vanish. It has a positive step satisfying
`IsKPReducibilityExponent` and integer endpoints \(a\le b\).
The input character is `ω : Subgroup.center (G r).Extension →* ℂˣ`.
The product and constituent predicates have a genuine smooth
representation `P` of \(\widetilde G_r\) as their last argument.
The [multisegment page](KPMultisegment.md) describes the segment
presentations, their ordered shapes and the parameter-\(c\)
specialization of the supplied cocycle family.

## Compatibility of the central character

For `0 < d.length`, `d.IsCompatible ω` uses the
shape `B := d.cuspidalShape`, obtained by listing the member
ranks of the segments in order. It asks for a
`NormalizedTwoCocycle.MapData` comparison from `blockLeviCocycle`
for `B`, the cocycles `K`, pairing `H` and parameter `c` to `G r`,
over the block embedding and the identity on the coefficients.
The predicate `CentralCharacterCompatible` says that the
tensor of the `d.cuspidalFactors` restricted to the block
determinant-power subgroups acts through \(\omega\) on the
intersection of its acting group with the ambient centre.

For the Kazhdan–Patterson covers this is the condition (4.7).
Indeed, (4.3c) and (4.3g) identify that intersection with the
preimage of the scalar matrices \(\lambda I_r\) with
\(\lambda\in F^{\times n}\). Equivalently, on the intersection
all \(\lambda^{r_i}\) are \(n\)-th powers, so \(\lambda^r\) is
an \(n\)-th power. Centrality gives the same for
\(\lambda^{r(2c+1)-1}\), hence for \(\lambda\). This describes
the same subgroup for the shape of the segment degrees and for
its refinement. The ascending segment induction and its
irreducible subrepresentation or quotient have the same scalar
action on the centre of the segment cover. On the small scalar
subgroup that action is the product of the member actions, by
(4.7). Consequently compatibility for the refined cuspidal
family agrees with compatibility for the ordered \(Z\) or \(L\)
factors, for any segment witnesses. The comparison cochains
differ by a character of the block group through its determinants
with values in \(\mu_n(F)\), so the restriction used in this
condition is independent of the comparison. This is the
determinant-power argument in the proof of Proposition 4.13.

For `d.length = 0`, `d.IsCompatible ω` requires that the
character agree with \(\epsilon\) on the coefficient inclusion
in the centre. The degree is then zero and the extension of
\(\mathrm{GL}_0(F)\) is its coefficient group. This supplies the
character for the empty product in the rank-zero case of
Theorem 7.5.

## Products and constituents

For a nonempty `d`, `d.IsSocleProduct ω P` asks for each block of
`d.shape` for an inner character and a genuine smooth block
satisfying `IsKPSegmentSocle` for that segment and character.
It then asks for a comparison of the block cocycle for
`d.shape` with the ambient cocycle and a genuine smooth model
on the covered Levi satisfying `IsGenuineMetaplecticTensorProduct`
for these blocks and \(\omega\). This predicate requires
irreducibility, scalar action by \(\omega\) on the ambient centre
and a nonzero morphism from the restricted block tensor on the
determinant-power subgroup. The predicate on `P` identifies it
by an isomorphism with the `kpNormalizedInduction` of that model.
This is the product of §5.2 with the tensor product of (4.8).
`d.IsCosocleProduct ω P` has the same conditions with
`IsKPSegmentHead` on each block. The inner characters are
existential witnesses. The weak equivalence observation after
Definition 7.3 explains their omission in the source product
notation: changing them gives equivalent restrictions to the
determinant-power subgroups by Definition 4.2 and Remark 4.4.
For an empty `d`, both product predicates require a
one-dimensional `P` with scalar character \(\omega\).

`d.IsZelevinskySocle ω P` and `d.IsLanglandsHead ω P` require
`d.IsPrecedenceOrdered`. They identify `P` with the irreducible
socle of some `IsSocleProduct` or the irreducible cosocle
of some `IsCosocleProduct`, respectively, using
`IsIrreducibleSocle` and `IsIrreducibleHead`. These predicates
require an actual embedding or quotient map and uniqueness
of the image or kernel among the irreducible subobjects or
quotients. The definitions express when supplied representations
realize the products and constituents.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087. The centre
and power subgroups are in §4.1, pp. 1062–1063 (PDF pp. 22–23).
The tensor product and compatibility are in §§4.2–4.3, especially
Remark 4.8, (4.7), (4.8) and the proof of Proposition 4.13,
pp. 1065–1067 (PDF pp. 25–27). The normalized product is in §5.2,
p. 1069 (PDF p. 29). The segment representations and their weak
equivalence classes are in Proposition 7.2 and the paragraph
after Definition 7.3, pp. 1082–1083 (PDF pp. 42–43). The
multisegment products and rank-zero convention use Theorem 7.5,
p. 1084 (PDF p. 44). [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
