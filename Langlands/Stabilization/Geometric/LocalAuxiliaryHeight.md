# Almost compact stable classes on an auxiliary extension

`AuxiliaryHeight` constructs a space of stable orbital functions from a
`StableSpace` and a supplied height. It provides a step toward the local
construction in Arthur, *A stable trace formula III. Proof of the main
theorems*, §3, (3.2′) and (3.9). The chart height upstairs is the pullback
of a locally constant height on the stable semisimple parameters downstairs,
so it is constant along the auxiliary central kernel.

Arthur distinguishes the kernel $\widetilde C'$ of the auxiliary projection
from the inverse image $\widetilde Z'$ of $Z$ (p. 8). For the projection
$\widetilde M'\to M'$, `Auxiliary.testSpace` imposes a character only on
$\widetilde C'$. Identifying the construction with Arthur's target for the
prescribed central data would also require equivariance under all of
$\widetilde Z'$ with character $\widetilde\zeta'$ and comparison of the
resulting orbital values. Compactness after projection on the supplied
height slices also requires a separate comparison with compactness on the
full logarithmic height fibres of §3 (p. 28). This module proves neither
identification.

`AuxiliaryHeight.tests` consists of functions upstairs invariant on both sides
by a single compact open subgroup, with each height slice belonging to
`Auxiliary.testSpace`. In particular each slice has compact support after
projection, and the whole function transforms by the inverse auxiliary
character (`central`). Applying the stable orbital quotient to each slice
gives the linear map `slices`. Its range `orbital` imposes the requirement
that one function realize all slices. Regular evaluation reads the slice at
the height of the point.

## Compact tests and evaluation

`auxiliary_uniform` proves uniform smoothness of a compact auxiliary test
without imposing compactness of its support upstairs. Around a lift of a
point in the projected support, local constancy controls small left and right
translations throughout a neighbourhood of the lift. Openness of the
projection and central equivariance give the same equality over a neighbourhood
downstairs for every lift. Compactness of the projected support makes the
translation neighbourhood uniform. Van Dantzig's theorem gives a compact
open subgroup inside both neighbourhoods. Inverse translations handle a point
outside the support translated into it.

On a compact test, cutting at a height is the clopen cut on stable parameters
(`slice_eq_cut`). Thus a compact class maps into `orbital` by `ofCompact`,
with unchanged regular evaluations and hence injectively. Cutting the same
slice twice does not change it, so `eval_slice` gives zero off its height.
In characteristic zero, `ext` applies `StableRestriction.eq_of_eval` with
`stableSeparation` slice by slice. Equality on the regular points that are
also regular in the specified ambient auxiliary group suffices.
