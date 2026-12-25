# Simultaneous transfer from the local assertions

`localNonarchimedean` proves `LocalNonarchimedeanStatement` of
[LocalImage](LocalImage.md), a conditional form of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.4.11(i), pp. 95–96, with inputs from I.4.12, pp. 96–101.

The statement fixes a local family over a nonarchimedean local field of
characteristic zero, row laws, compatible data, a grading, individual
transfer existence on the proper pairs and on top, and assumes the
source grading property, the target leading inclusion, detection and
lifting on the invariant proper Levi cuspidal pieces, finite elliptic
inversion and the local comparison of [Elliptic](Elliptic.md). Its
conclusion is `NonarchimedeanStatement D m` for the diagram `D` and the
normalized rows `m` of the family: some transfer `T` satisfies the row
identities, every other transfer equals `T`, and `T` is injective, has
image the projection `D.projected` of the simultaneous families, and maps
`D.cuspidal`, the intersection of the kernels of the source constant
terms, onto `D.cuspidalTarget`, the product of the fixed stable cuspidal
spaces.

The proof is the application of `LocalFamily.nonarchimedean_of_parts`
to three theorems about the same product `LocalFamily.transfer` of the
individual transfers:

* [localInjectivity](LocalInjectivity.md) proves
  `LocalInjectivityStatement`, the injectivity of this product;
* [localRange](LocalRange.md) proves `LocalRangeStatement`, whose last
  conjunct is the equality of its image with `D.projected`;
* [localCuspidal](LocalCuspidal.md) proves `LocalCuspidalStatement`,
  the equality of the image of `D.cuspidal` with `D.cuspidalTarget`.

`LocalFamily.nonarchimedean_of_parts` takes `LocalFamily.transfer` as
the witness, its row identities from `LocalFamily.transfers` and its
uniqueness from `LocalFamily.unique`, and the three image properties
from these theorems, each applied to the hypotheses it needs.
