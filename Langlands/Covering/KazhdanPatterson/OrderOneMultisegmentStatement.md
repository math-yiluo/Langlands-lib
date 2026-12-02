# Covered and linear multisegments in degree one

`OrderOneMultisegmentStatement` compares the two constituent
relations of Kaplan, Lapid and Zou, Theorem 7.5, with the
ordinary multisegment constructions in degree one. The
comparison uses the actual ordered products over the same
nonarchimedean local field.

## Inputs

The quantifiers use one universe. The field \(F\) has instances
`Field`, `ValuativeRel`, `TopologicalSpace` and
`IsNonarchimedeanLocalField`. The covering degree is \(1\), with
`hn : ((1 : ℕ) : F) ≠ 0` and
`hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1`.
Use cocycles `K s` on \(\mathrm{GL}_s(F)\) with coefficients
`rootsOfUnity 1 F`, a pairing `H : Fˣ →* Fˣ →* rootsOfUnity 1 F`,
and `c : ℤ`. Put `G s := (K s).pointwiseMul (determinantTwist H c)`.
The family `D s : LocalSplitData (projection (G s))` supplies
open local splittings and the cover topologies. The
coefficient character is `ε : FaithfulCoefficientCharacter
(rootsOfUnity 1 F)`. The ordinary field data `T` are
`LocalFieldData.ofInstances F` on
`AllFieldBZ.LocalFieldPackage.ofField F`.

The input `d : KPMultisegmentOrdering … r` enumerates
`KPCuspidalSegment` presentations whose degrees sum to \(r\).
The bases are irreducible, genuine and quasicuspidal in
positive rank, and the exponents are positive reducibility
steps. Each segment has an integer start and positive length.
The empty enumeration has degree zero.

## Ordinary data and comparisons

`OrderOneMultisegmentComparison` gives for each position \(i\)
an actual ordinary supercuspidal representation \(A_i\), of
the base rank of `d.segments i`, isomorphic to the
`orderOneToLinear` transport of that segment's first member.
The ordinary segment in position \(i\) begins at `(A i).isoClass`
and has the same length as the covered segment. Therefore the
ordinary segment degrees are the block sizes of `d.shape`.
The proposition asserts that `d.IsPrecedenceOrdered` is
equivalent to `T.IsPrecedenceOrdered` for this ordinary family.

Fix a character \(\omega\) of the centre of the rank-\(r\)
cover, and a genuine smooth representation \(X\) of that
cover on which the centre acts through \(\omega\). Its
ordinary transport is `X₀ := (orderOneToLinear …).obj X`.

- `d.IsZelevinskySocle ω X` holds exactly when actual ordinary
  blocks make `X₀` a `SegmentProductDatum.IsZelevinskySocle` for
  this family. This predicate uses the linear order condition,
  the socle representation of each segment, and the unique
  irreducible socle of their normalized product.
- `d.IsLanglandsHead ω X` holds exactly when there are actual
  ordinary block representations satisfying `T.IsSegmentHead`
  in every position, with the same linear order condition,
  for which `X₀` is the irreducible cosocle of their ordinary
  `SegmentProductDatum.induced`. This uses the actual
  quotient-map and kernel relation `IsIrreducibleHead`.

In degree one, weak equivalence on cuspidal representations
is isomorphism by Definition 4.2, since a determinant twist
of order dividing \(1\) is trivial. The unit step in
Zelevinsky's §1.11 identifies the sets of members with the
ordinary intervals starting at the transported first
factors. Thus weak precedence agrees with ordinary
precedence. The segment constituents agree under transport
by the degree-one segment comparison. The normalized product
of the resulting blocks agrees with the ordinary tensor
followed by induction in the same block order. The
constituent conditions are preserved by transport of the
actual intertwiners. In degree zero the product of no
segments gives the genuine line and the ordinary unit
representation, in keeping with Zelevinsky's §1.7.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087.
See §4.1 and Definition 4.2, pp. 1061–1063 (PDF pp. 21–23),
§5.2, p. 1069 (PDF p. 29), and §7, pp. 1082–1084
(PDF pp. 42–44), especially Theorem 7.5.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

Zelevinsky, *Induced representations of reductive p-adic
groups II. On irreducible representations of GL(n)*,
Ann. Sci. Éc. Norm. Supér. (4) 13 (1980), 165–210.
See §1.7, p. 173 (PDF p. 10), on the rank-zero unit,
§1.11, p. 175 (PDF p. 12), on the reducibility step,
§3.1, p. 180 (PDF p. 17), on the linear segment,
Theorem 6.1, p. 188 (PDF p. 25), on the ordered socle
classification, and §9.1, p. 197 (PDF p. 34), on
the special segment cosocle. [doi:10.24033/asens.1379](https://doi.org/10.24033/asens.1379)
