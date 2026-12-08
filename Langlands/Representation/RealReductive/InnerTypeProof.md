# Inner type and connected real points

`Langlands.RealReductive.innerType` proves `InnerTypeStatement` by introducing
the conjunction of the following three theorems at the same universes.
[Statement and references](InnerTypeStatement.md)

- `innerTypeLieCenter` proves that under inner type the adjoint action fixes
  the center of the real Lie algebra pointwise.
  [Lie algebra center](InnerTypeLieCenterProof.md)
- `innerTypeEnvelopingCenter` proves that under inner type the extended adjoint
  action fixes the center of the complex universal enveloping algebra pointwise.
  [Enveloping algebra center](InnerTypeEnvelopingCenterProof.md)
- `connectedRealPointsInnerType` proves that `IsConnectedRealPoints` implies
  `IsInnerType`.
  [Connected real points](InnerTypeConnectedProof.md)
