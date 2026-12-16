# Everywhere regular Higgs fields

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), p. 59, defines the regular locus just before Proposition 4.3.3 by
factorization through the quotient of the regular open in the twisted Lie
bundle. The proposition includes openness, nonempty fibres and the torsor
property. This module constructs the open on each test scheme and proves its
factorization property. Nonemptiness and the Picard action require further
input.

Let `X` be proper over `B`. Take an `X`-scheme `V` with a left action of a
group scheme `G`, and an open `U` in `V`. In the application `V` is the
line-bundle twist of the Lie algebra and `U` is its regular locus. This
condition tests every point of the curve. The separate `genericallyRegular`
construction in `Cameral` tests for a regular semisimple value somewhere in
the fibre of the characteristic section.

`HiggsPair.StableOpen G U` says that the inverse images of `U` under the
action and the second projection coincide. It is preserved by base change.
On a family the inverse image of `U` by the equivariant field has open image
`fieldOpen` on the curve family, since the torsor projection is flat and
locally of finite presentation. Under stability this inverse image is
saturated. Indeed, two points over the same base point lift together to a
point of the fibre product. Its two projections, viewed as generalized
points, differ by a unique translate by simple transitivity. Equivariance
and stability then give the same membership test for the two points.
Surjectivity of the torsor projection and the lifting property of an open
immersion give `fieldOpen_all_iff`.

`everywhereOpen` removes the image of the closed complement along the proper
projection to the test scheme. Applying it to `fieldOpen` defines
`regularLocus`. The images in both steps commute with base change by
surjectivity on points of the comparison with the set-theoretic pullback.
`regularLocus_eq` gives invariance under isomorphisms. For a stable open,
`mem_regularLocus` tests every point of the bundle over a specified
parameter, and `factors_regularLocus_iff` identifies factorization of any
change of test scheme through the constructed open with factorization of the
pulled-back field through the pulled-back target open. Its statement keeps
both successive pullbacks explicit.
