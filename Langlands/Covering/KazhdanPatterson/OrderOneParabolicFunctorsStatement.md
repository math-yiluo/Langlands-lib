# Normalized parabolic functors in degree one

`OrderOneParabolicFunctorsStatement` compares the normalized
induction and Jacquet functors of Kaplan, Lapid and Zou, §5.1,
with the ordinary linear functors when \(n=1\).

## Data and transports

The field \(F\) has instances `Field`, `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`. The
quantifiers use a field universe and a separate representation
carrier universe. Take a rank \(r\), a central cocycle `σ`
on \(\mathrm{GL}_r(F)\) with coefficients `rootsOfUnity 1 F`,
`D : LocalSplitData (projection σ)`, and
`ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F)`.
The block shape `B : BlockShape r` specifies the standard
upper parabolic with ordered Levi blocks. The covered
functors use `D.topology` and the proof that \(1\ne 0\) in \(F\).

`orderOneLeviEquiv` restricts `orderOneCoverEquiv` to the full
preimage of this Levi, then uses `B.leviEquivContinuous` in
the inverse direction to identify it with the product of the
linear blocks. `orderOneLeviToLinear` transports genuine smooth
objects by pulling back along the inverse of that equivalence.
On the ambient group the transport is `orderOneToLinear`,
defined by inverse pullback along the cover projection.

The ordinary field data are
`LocalFieldData.ofInstances F` on
`AllFieldBZ.LocalFieldPackage.ofField F`, so the underlying
field, valuation, and topology are the ones used by the cover.
The ordinary functors are `T.normalizedParabolicInductionFunctor B`
and `T.normalizedJacquetFunctor B` for those data.

## Comparisons

`OrderOneParabolicFunctorComparison` asserts two natural
isomorphisms for the fixed cover and shape.

1. Covered `kpNormalizedInduction`, followed by ambient
   transport, is naturally isomorphic to Levi transport
   followed by ordinary normalized induction.
2. Covered `kpNormalizedJacquet`, followed by Levi transport,
   is naturally isomorphic to ambient transport followed by
   the ordinary normalized Jacquet functor.

In the degree-one case projection identifies the covered
parabolic, Levi and canonically lifted radical with the
ordinary subgroups. The inverse projection is the lift on the
radical because the kernel is trivial. On the radical,
conjugation by a Levi element corresponds to conjugation by
its projection. The Haar modulus therefore corresponds to
the modulus of that ordinary action, given by the block
determinants. These identifications give the same projection
and positive half-modulus in induction and the inverse
half-modulus in coinvariants, as in §5.1. The natural
isomorphisms compare the functors on representations and
intertwiners.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087.
See §4.1, pp. 1061–1063 (PDF pp. 21–23), for the degree and
the covering Levi, and §5.1, p. 1067 (PDF p. 27), for the
radical, Levi inflation, normalization and coinvariants.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
