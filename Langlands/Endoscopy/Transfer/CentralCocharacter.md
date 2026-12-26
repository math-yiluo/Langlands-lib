# Common Levi rows along two linked cocharacters

`CentralCocharacterStatement` is a criterion for constant-term matching over a
nonarchimedean local field of characteristic zero. It applies to a single
`RelevantLevi D` with the data below. The geometric assertion makes no
assumption about invariance of the transfer factor under translation.

* A `CentralCocharacter.Direction` is a rational central cocharacter of a Levi,
  fixed by its twist, whose image in the ambient group has exactly that Levi
  as scheme-theoretic centralizer. `Direction.point` evaluates it at a rational
  point of the multiplicative group. The centralizer condition is the part of
  a parabolic presentation needed for generic regularity.
* `CentralCocharacter.Aligned` includes `LeviMatching.Forward` for the two norm
  charts and directions for the source Levi and the **upstairs** auxiliary Levi.
  At every parameter the projection of the auxiliary value is the geometric
  central norm of the source value, in the sense of `CentralNorm.Linked`.
  Existence of such a simultaneous choice is a hypothesis.

For each lower strong row, all but finitely many rational parameters translate
it into `AuxiliaryLevi.commonRows`. Thus the translated point is still strong
below, is regular in the ambient auxiliary group and gives a strong ambient
row. The finite exceptional set can depend on the row. The source class need
only have a representative over the algebraic closure.

`Aligned.Preserves` requires `CentralTranslation.Measures` and invariance of
the relative factor on translated pairs whenever the two central values are
sufficiently close to the identity. The filter is pulled back from the product
of the two centres. In particular it tests **all** parameters giving values in
some such neighbourhood. With this local assumption, `CentralApproach` holds
for the common rows, and under `CentralExtensionStatement` and its three
premises, matching passes to the specified constant terms. This implication
uses no prior existence of a match for the source constant term.

The criterion is derived from the fixed-subgroup argument of
`SimultaneousTransfer.LeviSeparation` applied to prescribed directions,
geometric inclusion of related classes as in `LeviMatching.Forward.geometric`,
and the small-translation argument of `Transfer.CentralExtension`. A single
parameter must work for the two centres, which motivates the product filter.
